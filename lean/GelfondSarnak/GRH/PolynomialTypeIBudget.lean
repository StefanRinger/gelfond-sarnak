import GelfondSarnak.GRH.PolynomialTypeIOptimization

/-! # Numerical budgets for the original higher Type I cutoff

Every reciprocal is estimated at the actual chosen window or at the
positive long-interval threshold. The bounds keep the full denominator
range and all permitted dilations.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:classical-prime-minor-leading.
A fixed real exponent budget converts the complete cutoff range into
an upper bound by the original dyadic scale. -/
theorem higher_typeI_cutoff_power_le_scale (degree : ℕ)
    {scale cutoff exponent : ℝ} (hscale : 1 ≤ scale)
    (hcutoff : 0 ≤ cutoff) (hcutoffScale : cutoff ≤ scale ^ degree)
    (hexponent : 0 ≤ exponent) (hbudget : (degree : ℝ) * exponent ≤ 1) :
    cutoff ^ exponent ≤ scale := by
  calc
    _ ≤ (scale ^ degree) ^ exponent :=
      Real.rpow_le_rpow hcutoff hcutoffScale hexponent
    _ = scale ^ ((degree : ℝ) * exponent) :=
      (Real.rpow_natCast_mul (by linarith : 0 ≤ scale) degree exponent).symm
    _ ≤ scale ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hscale hbudget
    _ = scale := Real.rpow_one scale

/-- Paper: a:classical-prime-minor-leading.
A quotient by the original scale has the required beta saving whenever
the combined fixed exponent fits the exact degree budget. -/
theorem higher_typeI_cutoff_power_div_scale (degree : ℕ) (hdegree : 1 ≤ degree)
    {scale cutoff exponent : ℝ} (hscale : 1 ≤ scale)
    (hcutoff : 0 < cutoff) (hcutoffScale : cutoff ≤ scale ^ degree)
    (hexponent : 0 ≤ exponent)
    (hbudget : (degree : ℝ) * (exponent + higherTypeIBeta degree) ≤ 1) :
    cutoff ^ exponent / scale ≤ cutoff ^ (-higherTypeIBeta degree) := by
  have hscalePositive : 0 < scale := by linarith
  have hbeta := (higherTypeIBeta_pos degree hdegree).le
  have hpower := higher_typeI_cutoff_power_le_scale degree hscale hcutoff.le
    hcutoffScale (add_nonneg hexponent hbeta) hbudget
  apply (div_le_iff₀ hscalePositive).mpr
  calc
    _ = cutoff ^ (-higherTypeIBeta degree) *
        cutoff ^ (exponent + higherTypeIBeta degree) := by
      rw [← Real.rpow_add hcutoff]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)

/-- Paper: a:classical-prime-minor-leading.
The denominator contribution of every permitted dilation has the
common saving, uniformly throughout the original minor-arc range. -/
theorem higher_typeI_first_grid_term (degree : ℕ) (hdegree : 2 ≤ degree)
    {cutoff denominator multiplier : ℝ} (hcutoff : 1 ≤ cutoff)
    (hdenominator : cutoff ≤ denominator) (hmultiplier : 0 ≤ multiplier)
    (hmultiplierCutoff : multiplier ≤ cutoff ^ (2 * higherTypeIBeta degree)) :
    multiplier ^ degree / denominator ≤ cutoff ^ (-higherTypeIBeta degree) := by
  have hcutoffPositive : 0 < cutoff := by linarith
  have hpower := pow_le_pow_left₀ hmultiplier hmultiplierCutoff degree
  rw [← Real.rpow_mul_natCast hcutoffPositive.le] at hpower
  calc
    _ ≤ cutoff ^ ((2 * higherTypeIBeta degree) * (degree : ℝ)) / cutoff :=
      div_le_div₀ (by positivity) hpower hcutoffPositive hdenominator
    _ = cutoff ^ ((2 * higherTypeIBeta degree) * (degree : ℝ) - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hcutoffPositive]
      congr 1
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hcutoff (by
      have h := (higher_typeI_exponent_reserves degree hdegree).1
      nlinarith)

/-- Paper: a:classical-prime-minor-leading.
The extra scale budget used by the genuinely shorter long-cutoff
threshold holds at every degree at least two. -/
theorem higher_typeI_threshold_exponent_budget (degree : ℕ) (hdegree : 2 ≤ degree) :
    (degree : ℝ) *
      (((2 * (degree : ℝ) + 5 / 2) * higherTypeIBeta degree) +
        higherTypeIBeta degree) ≤ 1 ∧
    (degree : ℝ) * (3 * higherTypeIBeta degree + higherTypeIBeta degree) ≤ 1 := by
  have hd : (2 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hdpos : (0 : ℝ) < degree := by linarith
  have hden : 0 < 16 * (degree : ℝ) ^ 2 := by positivity
  unfold higherTypeIBeta
  constructor
  · have heq : (degree : ℝ) *
        (((2 * (degree : ℝ) + 5 / 2) * (1 / (16 * (degree : ℝ) ^ 2))) +
          1 / (16 * (degree : ℝ) ^ 2)) =
        ((degree : ℝ) * (2 * (degree : ℝ) + 7 / 2)) /
          (16 * (degree : ℝ) ^ 2) := by ring
    rw [heq]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  · have heq : (degree : ℝ) *
        (3 * (1 / (16 * (degree : ℝ) ^ 2)) + 1 / (16 * (degree : ℝ) ^ 2)) =
        (4 * (degree : ℝ)) / (16 * (degree : ℝ) ^ 2) := by ring
    rw [heq]
    apply (div_le_iff₀ hden).mpr
    nlinarith

/-- Paper: a:classical-prime-minor-leading.
The geometric-height contribution uses the actual positive long-cutoff
threshold and retains the factor from dilation. -/
theorem higher_typeI_second_grid_term (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff multiplier : ℝ} (hscale : 1 ≤ scale)
    (hcutoff : 1 ≤ cutoff) (hcutoffScale : cutoff ≤ scale ^ degree)
    (hmultiplier : 0 < multiplier)
    (hmultiplierCutoff : multiplier ≤ cutoff ^ (2 * higherTypeIBeta degree)) :
    multiplier ^ degree /
        (scale / multiplier * cutoff ^ (-higherTypeIBeta degree / 2)) ≤
      cutoff ^ (-higherTypeIBeta degree) := by
  have hscalePositive : 0 < scale := by linarith
  have hcutoffPositive : 0 < cutoff := by linarith
  have hbeta := higherTypeIBeta_pos degree (by omega)
  have hmultiplierPower := pow_le_pow_left₀ hmultiplier.le hmultiplierCutoff (degree + 1)
  rw [← Real.rpow_mul_natCast hcutoffPositive.le] at hmultiplierPower
  have hpower : multiplier ^ (degree + 1) * cutoff ^ (higherTypeIBeta degree / 2) ≤
      cutoff ^ ((2 * (degree : ℝ) + 5 / 2) * higherTypeIBeta degree) := by
    calc
      _ ≤ cutoff ^ ((2 * higherTypeIBeta degree) * ((degree + 1 : ℕ) : ℝ)) *
          cutoff ^ (higherTypeIBeta degree / 2) :=
        mul_le_mul_of_nonneg_right hmultiplierPower (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hcutoffPositive]
        push_cast
        congr 1
        ring
  calc
    _ = (multiplier ^ (degree + 1) * cutoff ^ (higherTypeIBeta degree / 2)) /
        scale := by
      rw [show -higherTypeIBeta degree / 2 = -(higherTypeIBeta degree / 2) by ring,
        Real.rpow_neg hcutoffPositive.le, pow_succ]
      field_simp [hmultiplier.ne', hscalePositive.ne',
        (Real.rpow_pos_of_pos hcutoffPositive (higherTypeIBeta degree / 2)).ne']
    _ ≤ cutoff ^ ((2 * (degree : ℝ) + 5 / 2) * higherTypeIBeta degree) / scale :=
      div_le_div_of_nonneg_right hpower hscalePositive.le
    _ ≤ _ := higher_typeI_cutoff_power_div_scale degree (by omega) hscale
      hcutoffPositive hcutoffScale (by positivity)
      (higher_typeI_threshold_exponent_budget degree hdegree).1

/-- Paper: a:classical-prime-minor-leading.
The reciprocal of the actual floor window has a beta saving. -/
theorem higher_typeI_window_inverse (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff multiplier window : ℝ} (hscale : 1 ≤ scale)
    (hcutoff : 1 ≤ cutoff) (hcutoffScale : cutoff ≤ scale ^ degree)
    (hmultiplier : 0 < multiplier)
    (hmultiplierCutoff : multiplier ≤ cutoff ^ (2 * higherTypeIBeta degree))
    (hwindow : (scale / multiplier * cutoff ^ (-higherTypeIBeta degree)) / 2 ≤ window) :
    window⁻¹ ≤ 2 * cutoff ^ (-higherTypeIBeta degree) := by
  have hscalePositive : 0 < scale := by linarith
  have hcutoffPositive : 0 < cutoff := by linarith
  have hbeta := higherTypeIBeta_pos degree (by omega)
  have hpower : multiplier * cutoff ^ higherTypeIBeta degree ≤
      cutoff ^ (3 * higherTypeIBeta degree) := by
    calc
      _ ≤ cutoff ^ (2 * higherTypeIBeta degree) * cutoff ^ higherTypeIBeta degree :=
        mul_le_mul_of_nonneg_right hmultiplierCutoff (by positivity)
      _ = _ := by rw [← Real.rpow_add hcutoffPositive]; congr 1 <;> ring
  calc
    _ ≤ ((scale / multiplier * cutoff ^ (-higherTypeIBeta degree)) / 2)⁻¹ :=
      inv_anti₀ (by positivity) hwindow
    _ = 2 * ((multiplier * cutoff ^ higherTypeIBeta degree) / scale) := by
      rw [Real.rpow_neg hcutoffPositive.le]
      field_simp [hmultiplier.ne', hscalePositive.ne',
        (Real.rpow_pos_of_pos hcutoffPositive (higherTypeIBeta degree)).ne']
    _ ≤ 2 * (cutoff ^ (3 * higherTypeIBeta degree) / scale) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpower hscalePositive.le)
        (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (higher_typeI_cutoff_power_div_scale degree (by omega) hscale
        hcutoffPositive hcutoffScale (by positivity)
        (higher_typeI_threshold_exponent_budget degree hdegree).2) (by norm_num)

/-- Paper: a:classical-product-grid.
The product of the actual lower floor bound and the long-cutoff
threshold has exactly the original scale to degree s. -/
theorem higher_typeI_window_product_identity (degree : ℕ) (hdegree : 1 ≤ degree)
    (scale multiplier beta : ℝ) {cutoff : ℝ} (hcutoff : 0 < cutoff) :
    ((scale / multiplier * cutoff ^ (-beta)) / 2) ^ (degree - 1) *
        (scale / multiplier * cutoff ^ (-beta / 2)) =
      (scale / multiplier) ^ degree / (2 : ℝ) ^ (degree - 1) *
        cutoff ^ (-beta * ((degree : ℝ) - 1 / 2)) := by
  have hpower : (cutoff ^ (-beta)) ^ (degree - 1) * cutoff ^ (-beta / 2) =
      cutoff ^ (-beta * ((degree : ℝ) - 1 / 2)) := by
    rw [← Real.rpow_mul_natCast hcutoff.le, ← Real.rpow_add hcutoff]
    congr 1
    rw [Nat.cast_sub hdegree, Nat.cast_one]
    ring
  calc
    _ = ((scale / multiplier) ^ (degree - 1) * (scale / multiplier)) /
          (2 : ℝ) ^ (degree - 1) *
          ((cutoff ^ (-beta)) ^ (degree - 1) * cutoff ^ (-beta / 2)) := by
      rw [div_pow, mul_pow]
      ring
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hdegree, hpower]

/-- Paper: a:classical-product-grid.
The upper denominator contribution at the lower floor bound retains
its exact power of two and all dilation factors. -/
theorem higher_typeI_last_grid_identity (degree : ℕ) (hdegree : 1 ≤ degree)
    {scale cutoff multiplier : ℝ} (hscale : 0 < scale)
    (hcutoff : 0 < cutoff) (hmultiplier : 0 < multiplier) (beta : ℝ) :
    (2 * scale ^ degree / cutoff) /
        (((scale / multiplier * cutoff ^ (-beta)) / 2) ^ (degree - 1) *
          (scale / multiplier * cutoff ^ (-beta / 2))) =
      (2 : ℝ) ^ degree * multiplier ^ degree *
        cutoff ^ (beta * ((degree : ℝ) - 1 / 2) - 1) := by
  rw [higher_typeI_window_product_identity degree hdegree scale multiplier beta hcutoff]
  rw [show -beta * ((degree : ℝ) - 1 / 2) =
      -(beta * ((degree : ℝ) - 1 / 2)) by ring, Real.rpow_neg hcutoff.le,
    Real.rpow_sub hcutoff, Real.rpow_one, div_pow]
  have htwo : (2 : ℝ) ^ degree = 2 * (2 : ℝ) ^ (degree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hdegree, pow_succ]
    ring
  rw [htwo]
  field_simp [hscale.ne', hcutoff.ne', hmultiplier.ne',
    (Real.rpow_pos_of_pos hcutoff (beta * ((degree : ℝ) - 1 / 2))).ne']

/-- Paper: a:classical-product-grid.
The fourth grid term has the required common saving at the original
upper denominator, with no loss of the floor or short-interval factors. -/
theorem higher_typeI_last_grid_term (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff denominator multiplier window : ℝ}
    (hscale : 0 < scale) (hcutoff : 1 ≤ cutoff)
    (hdenominator : 0 ≤ denominator)
    (hdenominatorUpper : denominator ≤ 2 * scale ^ degree / cutoff)
    (hmultiplier : 0 < multiplier)
    (hmultiplierCutoff : multiplier ≤ cutoff ^ (2 * higherTypeIBeta degree))
    (hwindow : (scale / multiplier * cutoff ^ (-higherTypeIBeta degree)) / 2 ≤ window) :
    denominator / (window ^ (degree - 1) *
        (scale / multiplier * cutoff ^ (-higherTypeIBeta degree / 2))) ≤
      (2 : ℝ) ^ degree * cutoff ^ (-higherTypeIBeta degree) := by
  have hcutoffPositive : 0 < cutoff := by linarith
  have hwidth : 0 < (scale / multiplier * cutoff ^ (-higherTypeIBeta degree)) / 2 :=
    by positivity
  have hthreshold : 0 < scale / multiplier * cutoff ^ (-higherTypeIBeta degree / 2) :=
    by positivity
  have hwindowPower := pow_le_pow_left₀ hwidth.le hwindow (degree - 1)
  have hproduct := mul_le_mul_of_nonneg_right hwindowPower hthreshold.le
  have hmultiplierPower := pow_le_pow_left₀ hmultiplier.le hmultiplierCutoff degree
  rw [← Real.rpow_mul_natCast hcutoffPositive.le] at hmultiplierPower
  calc
    _ ≤ (2 * scale ^ degree / cutoff) /
        (((scale / multiplier * cutoff ^ (-higherTypeIBeta degree)) / 2) ^ (degree - 1) *
          (scale / multiplier * cutoff ^ (-higherTypeIBeta degree / 2))) :=
      div_le_div₀ (by positivity) hdenominatorUpper (by positivity) hproduct
    _ = (2 : ℝ) ^ degree * multiplier ^ degree *
        cutoff ^ (higherTypeIBeta degree * ((degree : ℝ) - 1 / 2) - 1) :=
      higher_typeI_last_grid_identity degree (by omega) hscale hcutoffPositive
        hmultiplier (higherTypeIBeta degree)
    _ ≤ (2 : ℝ) ^ degree *
        cutoff ^ ((2 * higherTypeIBeta degree) * (degree : ℝ)) *
        cutoff ^ (higherTypeIBeta degree * ((degree : ℝ) - 1 / 2) - 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmultiplierPower (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ degree *
        cutoff ^ (higherTypeIBeta degree * (3 * (degree : ℝ) - 1 / 2) - 1) := by
      rw [mul_assoc, ← Real.rpow_add hcutoffPositive]
      congr 1
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hcutoff (by
        have h := (higher_typeI_exponent_reserves degree hdegree).2.1
        nlinarith)) (by positivity)

/-- The explicit fixed-degree constant for the four Type I grid terms. -/
def higherTypeIGridScaleConstant (degree : ℕ) : ℝ :=
  2 * (degree.factorial : ℝ) + 2 + (2 : ℝ) ^ degree

/-- Paper: a:classical-product-grid.
All four rational grid terms satisfy one common fixed-degree estimate.
The statement keeps the true threshold and the lower floor bound. -/
theorem higher_typeI_fourterm_budget (degree : ℕ) (hdegree : 2 ≤ degree)
    {scale cutoff denominator multiplier window : ℝ}
    (hscale : 1 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (hcutoffScale : cutoff ≤ scale ^ degree)
    (hdenominatorLower : cutoff ≤ denominator)
    (hdenominatorUpper : denominator ≤ 2 * scale ^ degree / cutoff)
    (hmultiplier : 0 < multiplier)
    (hmultiplierCutoff : multiplier ≤ cutoff ^ (2 * higherTypeIBeta degree))
    (hwindowOne : 1 ≤ window)
    (hwindow : (scale / multiplier * cutoff ^ (-higherTypeIBeta degree)) / 2 ≤ window) :
    ((degree.factorial : ℝ) * multiplier ^ degree) / denominator +
        ((degree.factorial : ℝ) * multiplier ^ degree) /
          (scale / multiplier * cutoff ^ (-higherTypeIBeta degree / 2)) +
        (window ^ (degree - 1))⁻¹ +
        denominator / (window ^ (degree - 1) *
          (scale / multiplier * cutoff ^ (-higherTypeIBeta degree / 2))) ≤
      higherTypeIGridScaleConstant degree * cutoff ^ (-higherTypeIBeta degree) := by
  have hfirst := mul_le_mul_of_nonneg_left
    (higher_typeI_first_grid_term degree hdegree hcutoff hdenominatorLower
      hmultiplier.le hmultiplierCutoff) (Nat.cast_nonneg degree.factorial : (0 : ℝ) ≤ degree.factorial)
  have hsecond := mul_le_mul_of_nonneg_left
    (higher_typeI_second_grid_term degree hdegree hscale hcutoff hcutoffScale
      hmultiplier hmultiplierCutoff) (Nat.cast_nonneg degree.factorial : (0 : ℝ) ≤ degree.factorial)
  have hwindowPositive : 0 < window := by linarith
  have hwindowPower : window ≤ window ^ (degree - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hwindowOne (show 1 ≤ degree - 1 by omega)
  have hthird := (inv_anti₀ hwindowPositive hwindowPower).trans
    (higher_typeI_window_inverse degree hdegree hscale hcutoff hcutoffScale
      hmultiplier hmultiplierCutoff hwindow)
  have hlast := higher_typeI_last_grid_term degree hdegree
    (show 0 < scale by linarith) hcutoff (by linarith) hdenominatorUpper
    hmultiplier hmultiplierCutoff hwindow
  unfold higherTypeIGridScaleConstant
  simp only [mul_div_assoc] at hfirst hsecond ⊢
  nlinarith

end

end GelfondSarnak.GRH
