import GelfondSarnak.GRH.PolynomialTypeILogBudget
import GelfondSarnak.GRH.PolynomialTypeIIRoot
import GelfondSarnak.GRH.PolynomialMinorParameters

/-! # The original higher Type I power saving -/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- A fixed-degree constant for the actual higher Type I power kernel. -/
def higherTypeIPowerConstant (degree : ℕ) : ℝ :=
  1 + 2 * ((degree - 1 : ℕ) : ℝ) +
    6 * ((2 : ℝ) ^ (degree - 1) - 1) +
    (2 : ℝ) ^ (degree - 1) * (higherTypeIGridLogConstant degree + 1)

/-- Paper: a:classical-prime-minor-leading.
The higher Type I power constant is uniformly at least one. -/
theorem higherTypeIPowerConstant_ge_one (degree : ℕ) :
    1 ≤ higherTypeIPowerConstant degree := by
  have hpower : (1 : ℝ) ≤ 2 ^ (degree - 1) := one_le_pow₀ (by norm_num)
  have hgrid := higherTypeIGridLogConstant_nonneg degree
  have hterm : 0 ≤ (2 : ℝ) ^ (degree - 1) * (higherTypeIGridLogConstant degree + 1) := by positivity
  unfold higherTypeIPowerConstant
  nlinarith [(Nat.cast_nonneg (degree - 1) : (0 : ℝ) ≤ (degree - 1 : ℕ))]

/-- Paper: a:classical-prime-minor-leading.
The three contributions to the actual Type I power kernel have the
same half-beta saving after the genuine floor choice. -/
theorem higher_typeI_kernel_budget (degree multiplier denominator : ℕ)
    (hdegree : 2 ≤ degree) (hmultiplier : 1 ≤ multiplier)
    {scale cutoff : ℝ} (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (hcutoffScale : cutoff ≤ scale ^ degree)
    (hmultiplierCutoff : (multiplier : ℝ) ≤ cutoff ^ (2 * higherTypeIBeta degree))
    (hdenominatorLower : cutoff ≤ (denominator : ℝ))
    (hdenominatorUpper : (denominator : ℝ) ≤ 2 * scale ^ degree / cutoff) :
    let window := ⌊scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)⌋₊
    let threshold := scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree / 2)
    ((degree - 1 : ℕ) : ℝ) / (window : ℝ) +
        6 * ((2 : ℝ) ^ (degree - 1) - 1) * (window : ℝ) / threshold +
        (2 : ℝ) ^ (degree - 1) *
          Real.sqrt (rationalProductGridBudget denominator
            (degree.factorial * multiplier ^ degree) (window ^ (degree - 1))
            (degree - 1) threshold) ≤
      higherTypeIPowerConstant degree * Real.log (2 * scale) ^ (4 * degree ^ 2) *
        cutoff ^ (-higherTypeIBeta degree / 2) := by
  intro window threshold
  let factor := Real.log (2 * scale) ^ (4 * degree ^ 2) *
    cutoff ^ (-higherTypeIBeta degree / 2)
  have hs : 0 < scale := by linarith
  have hr : 0 < cutoff := by linarith
  have hm : (0 : ℝ) < multiplier := by exact_mod_cast (show 0 < multiplier by omega)
  have hbeta := higherTypeIBeta_pos degree (by omega)
  have hlog := linear_minor_log_one_le hscale
  have hfactor : 0 ≤ factor := by dsimp only [factor]; positivity
  have hhalf : cutoff ^ (-higherTypeIBeta degree / 2) ≤ factor :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hlog)
  have hfull : cutoff ^ (-higherTypeIBeta degree) ≤ factor :=
    (Real.rpow_le_rpow_of_exponent_le hcutoff (by nlinarith)).trans hhalf
  have hw := higher_typeI_window_parameters degree (by omega) scale cutoff hscale
    hcutoff hcutoffScale multiplier hmultiplier hmultiplierCutoff
  change 2 ≤ window ∧ _ at hw
  have hthreshold : 0 < threshold := by dsimp only [threshold]; positivity
  have hwidthInverse := higher_typeI_window_inverse degree hdegree (by linarith)
    hcutoff hcutoffScale hm hmultiplierCutoff hw.2.1
  have hfirst : ((degree - 1 : ℕ) : ℝ) / (window : ℝ) ≤
      (2 * ((degree - 1 : ℕ) : ℝ)) * factor := by
    have h := mul_le_mul_of_nonneg_left
      (hwidthInverse.trans (mul_le_mul_of_nonneg_left hfull (by norm_num)))
      (Nat.cast_nonneg (degree - 1) : (0 : ℝ) ≤ (degree - 1 : ℕ))
    simpa only [window, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
  have hratio : (window : ℝ) / threshold ≤ cutoff ^ (-higherTypeIBeta degree / 2) := by
    calc
      _ ≤ (scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)) / threshold :=
        div_le_div_of_nonneg_right hw.2.2 hthreshold.le
      _ = _ := higher_typeI_width_threshold_ratio degree hs hr hmultiplier
  have htwoPower : (1 : ℝ) ≤ (2 : ℝ) ^ (degree - 1) := one_le_pow₀ (by norm_num)
  have hcoefficient : 0 ≤ 6 * ((2 : ℝ) ^ (degree - 1) - 1) := by positivity
  have hsecond : 6 * ((2 : ℝ) ^ (degree - 1) - 1) * (window : ℝ) / threshold ≤
      (6 * ((2 : ℝ) ^ (degree - 1) - 1)) * factor := by
    simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left (hratio.trans hhalf) hcoefficient
  have hgrid := higher_typeI_rational_grid_budget degree multiplier denominator hdegree
    hmultiplier hscale hcutoff hcutoffScale hmultiplierCutoff
    hdenominatorLower hdenominatorUpper
  have hsqrt := higher_minor_sqrt_power_budget (Real.log (2 * scale)) cutoff
    (higherTypeIGridLogConstant degree) _ (higherTypeIBeta degree)
    ((degree - 1) ^ 2) hlog hr (higherTypeIGridLogConstant_nonneg degree) hgrid
  have hlogPower : (degree - 1) ^ 2 ≤ 4 * degree ^ 2 := by
    have h := Nat.sub_le degree 1
    nlinarith
  have hsqrt' : Real.sqrt (rationalProductGridBudget denominator
      (degree.factorial * multiplier ^ degree) (window ^ (degree - 1))
      (degree - 1) threshold) ≤ (higherTypeIGridLogConstant degree + 1) * factor := by
    apply hsqrt.trans
    have hc : 0 ≤ higherTypeIGridLogConstant degree + 1 := by
      have h := higherTypeIGridLogConstant_nonneg degree
      linarith
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hlogPower) hc)
      (show 0 ≤ cutoff ^ (-higherTypeIBeta degree / 2) by positivity)
    simpa only [factor, mul_assoc] using h
  have hthird := mul_le_mul_of_nonneg_left hsqrt' (by positivity : 0 ≤ (2 : ℝ) ^ (degree - 1))
  have htotal : ((degree - 1 : ℕ) : ℝ) / (window : ℝ) +
      6 * ((2 : ℝ) ^ (degree - 1) - 1) * (window : ℝ) / threshold +
      (2 : ℝ) ^ (degree - 1) * Real.sqrt (rationalProductGridBudget denominator
        (degree.factorial * multiplier ^ degree) (window ^ (degree - 1))
        (degree - 1) threshold) ≤ higherTypeIPowerConstant degree * factor := by
    unfold higherTypeIPowerConstant
    nlinarith
  simpa only [factor, mul_assoc] using htotal

/-- Paper: a:classical-prime-minor-leading.
The genuinely short-cutoff branch obeys the same normalized power
budget, including arbitrarily short original intervals. -/
theorem higher_typeI_short_power_budget (degree : ℕ) (hdegree : 1 ≤ degree)
    {scale cutoff : ℝ} (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff)
    {multiplier : ℕ} (hmultiplier : 1 ≤ multiplier) :
    (scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree / 2)) ^
        (2 ^ (degree - 1)) ≤
      (2 * scale / (multiplier : ℝ)) ^ (2 ^ (degree - 1)) *
        (higherTypeIPowerConstant degree * Real.log (2 * scale) ^ (4 * degree ^ 2) *
          cutoff ^ (-higherTypeIBeta degree / 2)) := by
  have hs : 0 < scale := by linarith
  have hr : 0 < cutoff := by linarith
  have hm : (0 : ℝ) < multiplier := by exact_mod_cast (show 0 < multiplier by omega)
  have hbeta := higherTypeIBeta_pos degree hdegree
  have hlog := linear_minor_log_one_le hscale
  have hq0 : 0 ≤ cutoff ^ (-higherTypeIBeta degree / 2) := by positivity
  have hq1 : cutoff ^ (-higherTypeIBeta degree / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hcutoff (by nlinarith)
  have hthreshold : scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree / 2) ≤
      (2 * scale / (multiplier : ℝ)) * cutoff ^ (-higherTypeIBeta degree / 2) := by
    have h : 0 ≤ scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree / 2) := by positivity
    calc
      _ ≤ 2 * (scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree / 2)) := by linarith
      _ = _ := by ring
  have hqpow : (cutoff ^ (-higherTypeIBeta degree / 2)) ^ (2 ^ (degree - 1)) ≤
      cutoff ^ (-higherTypeIBeta degree / 2) := by
    simpa only [pow_one] using pow_le_pow_of_le_one hq0 hq1
      (show 1 ≤ (2 : ℕ) ^ (degree - 1) from one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2))
  have hbase : 1 ≤ higherTypeIPowerConstant degree * Real.log (2 * scale) ^ (4 * degree ^ 2) :=
    one_le_mul_of_one_le_of_one_le (higherTypeIPowerConstant_ge_one degree) (one_le_pow₀ hlog)
  calc
    _ ≤ ((2 * scale / (multiplier : ℝ)) * cutoff ^ (-higherTypeIBeta degree / 2)) ^
        (2 ^ (degree - 1)) := pow_le_pow_left₀ (by positivity) hthreshold _
    _ = (2 * scale / (multiplier : ℝ)) ^ (2 ^ (degree - 1)) *
        (cutoff ^ (-higherTypeIBeta degree / 2)) ^ (2 ^ (degree - 1)) := mul_pow _ _ _
    _ ≤ (2 * scale / (multiplier : ℝ)) ^ (2 ^ (degree - 1)) *
        cutoff ^ (-higherTypeIBeta degree / 2) :=
      mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hq0 hbase) (by positivity)

/-- Paper: a:classical-prime-minor-leading.
The real Type I power bound yields the same error as Type II. The
normalization uses only the true trivial bound by the enclosing interval. -/
theorem higher_typeI_root_from_power (degree : ℕ) (hdegree : 1 ≤ degree)
    {scale cutoff constant value normalizer : ℝ}
    (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff) (hconstant : 1 ≤ constant)
    (hvalue : 0 ≤ value) (hnormalizer : 0 < normalizer)
    (htrivial : value ≤ normalizer)
    (hpower : value ^ (2 ^ (degree - 1)) ≤ normalizer ^ (2 ^ (degree - 1)) *
      (constant * Real.log (2 * scale) ^ (4 * degree ^ 2) *
        cutoff ^ (-higherTypeIBeta degree / 2))) :
    value ≤ normalizer * constant * higherMinorError degree scale cutoff := by
  have hv0 : 0 ≤ value / normalizer := div_nonneg hvalue hnormalizer.le
  have hv1 : value / normalizer ≤ 1 := (div_le_one hnormalizer).mpr htrivial
  have hsmall : (value / normalizer) ^ (2 ^ (degree - 1)) ≤
      constant * Real.log (2 * scale) ^ (4 * degree ^ 2) *
        cutoff ^ (-higherTypeIBeta degree / 2) := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hnormalizer _)).mpr (by simpa only [mul_comm] using hpower)
  have hindex : 2 ^ (degree - 1) ≤ 2 ^ (2 * degree - 1) :=
    pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ)) (by omega)
  have hbig := (pow_le_pow_of_le_one hv0 hv1 hindex).trans hsmall
  have hroot := higher_typeII_root_budget degree hdegree scale cutoff constant
    (value / normalizer) hscale hcutoff hconstant hv0 hbig
  have h := (div_le_iff₀ hnormalizer).mp hroot
  unfold higherMinorError
  nlinarith

end

end GelfondSarnak.GRH
