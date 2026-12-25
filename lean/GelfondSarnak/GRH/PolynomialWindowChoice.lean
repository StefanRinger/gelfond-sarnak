import GelfondSarnak.GRH.LinearMinorBudgets

/-! # A genuine differencing window for the higher Type I argument

The original paper parameter ensures that the proposed window always
has at least two points. Its floor has the exact upper bound and loses
at most a factor two in the lower bound.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:classical-prime-minor-leading. The original small
parameter in the higher-degree minor-arc argument. -/
def higherTypeIBeta (degree : ℕ) : ℝ := 1 / (16 * (degree : ℝ) ^ 2)

/-- Paper: a:classical-prime-minor-leading. The window consumes at
most one quarter of the original scale exponent. -/
theorem higherTypeIBeta_scale_budget (degree : ℕ) (hdegree : 1 ≤ degree) :
    3 * (degree : ℝ) * higherTypeIBeta degree ≤ 1 / 4 := by
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hdenominator : 0 < 16 * (degree : ℝ) ^ 2 := by positivity
  unfold higherTypeIBeta
  rw [mul_one_div]
  apply (div_le_iff₀ hdenominator).mpr
  nlinarith

/-- Paper: a:classical-prime-minor-leading. The small-scale numerical
threshold for the differencing window is uniform from `X = 3` onward. -/
theorem two_le_rpow_three_quarters {scale : ℝ} (hscale : 3 ≤ scale) :
    2 ≤ scale ^ (3 / 4 : ℝ) := by
  have hscaleNonnegative : 0 ≤ scale := by linarith
  have hpower : (scale ^ (3 / 4 : ℝ)) ^ 4 = scale ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast hscaleNonnegative]
    norm_num
  have hfourth : (2 : ℝ) ^ 4 ≤ (scale ^ (3 / 4 : ℝ)) ^ 4 := by
    rw [hpower]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hscale 3
    norm_num at h ⊢
    linarith
  apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2)
    (Real.rpow_nonneg hscaleNonnegative _)).mp
  apply (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mp
  simpa only [← pow_mul] using hfourth

/-- Paper: a:classical-prime-minor-leading. In the actual Type I
parameter range, the unrounded window `X/m * R^(-beta)` is at least two.
Thus the choice of the window needs no exception for large scales. -/
theorem higher_typeI_window_scale_lower (degree : ℕ) (hdegree : 1 ≤ degree)
    (scale cutoff : ℝ) (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (hcutoffScale : cutoff ≤ scale ^ degree)
    (multiplier : ℕ) (hmultiplier : 1 ≤ multiplier)
    (hmultiplierCutoff : (multiplier : ℝ) ≤ cutoff ^ (2 * higherTypeIBeta degree)) :
    2 ≤ scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree) := by
  have hscalePositive : 0 < scale := by linarith
  have hscaleOne : 1 ≤ scale := by linarith
  have hcutoffPositive : 0 < cutoff := by linarith
  have hmultiplierPositive : (0 : ℝ) < multiplier := by exact_mod_cast hmultiplier
  have hbeta : 0 ≤ higherTypeIBeta degree := by unfold higherTypeIBeta; positivity
  have hbetaBudget := higherTypeIBeta_scale_budget degree hdegree
  have hpower := Real.rpow_le_rpow_of_nonpos hcutoffPositive hcutoffScale
    (show -3 * higherTypeIBeta degree ≤ 0 by nlinarith)
  have hidentity :
      scale ^ (1 - 3 * (degree : ℝ) * higherTypeIBeta degree) =
        scale * (scale ^ degree) ^ (-3 * higherTypeIBeta degree) := by
    calc
      _ = scale ^ (1 + (degree : ℝ) * (-3 * higherTypeIBeta degree)) := by
        congr 1
        ring
      _ = scale ^ (1 : ℝ) * scale ^ ((degree : ℝ) * (-3 * higherTypeIBeta degree)) :=
        Real.rpow_add hscalePositive _ _
      _ = _ := by rw [Real.rpow_one, Real.rpow_natCast_mul hscalePositive.le]
  have hsplit : scale * cutoff ^ (-3 * higherTypeIBeta degree) =
      scale / cutoff ^ (2 * higherTypeIBeta degree) *
        cutoff ^ (-higherTypeIBeta degree) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hcutoffPositive.le]
    rw [mul_assoc, ← Real.rpow_add hcutoffPositive]
    congr 1
    ring
  calc
    2 ≤ scale ^ (3 / 4 : ℝ) := two_le_rpow_three_quarters hscale
    _ ≤ scale ^ (1 - 3 * (degree : ℝ) * higherTypeIBeta degree) :=
      Real.rpow_le_rpow_of_exponent_le hscaleOne (by linarith)
    _ = scale * (scale ^ degree) ^ (-3 * higherTypeIBeta degree) := hidentity
    _ ≤ scale * cutoff ^ (-3 * higherTypeIBeta degree) :=
      mul_le_mul_of_nonneg_left hpower hscalePositive.le
    _ = scale / cutoff ^ (2 * higherTypeIBeta degree) *
        cutoff ^ (-higherTypeIBeta degree) := hsplit
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hscalePositive.le hmultiplierPositive hmultiplierCutoff)
      (Real.rpow_nonneg hcutoffPositive.le _)

/-- Paper: a:classical-prime-minor-leading. Flooring any admissible
window preserves at least two points and at least half the real width. -/
theorem floor_window_bounds (width : ℝ) (hwidth : 2 ≤ width) :
    2 ≤ ⌊width⌋₊ ∧ width / 2 ≤ (⌊width⌋₊ : ℝ) ∧ (⌊width⌋₊ : ℝ) ≤ width := by
  refine ⟨Nat.le_floor hwidth, ?_, Nat.floor_le (by linarith)⟩
  have hfloor := Nat.lt_floor_add_one width
  linarith

/-- Paper: a:classical-prime-minor-leading. The proposed higher Type I
window exists as the actual natural floor and has all three required
endpoint bounds, uniformly in the multiplier and the minor-arc scale. -/
theorem higher_typeI_window_parameters (degree : ℕ) (hdegree : 1 ≤ degree)
    (scale cutoff : ℝ) (hscale : 3 ≤ scale) (hcutoff : 1 ≤ cutoff)
    (hcutoffScale : cutoff ≤ scale ^ degree)
    (multiplier : ℕ) (hmultiplier : 1 ≤ multiplier)
    (hmultiplierCutoff : (multiplier : ℝ) ≤ cutoff ^ (2 * higherTypeIBeta degree)) :
    let width := scale / (multiplier : ℝ) * cutoff ^ (-higherTypeIBeta degree)
    2 ≤ ⌊width⌋₊ ∧ width / 2 ≤ (⌊width⌋₊ : ℝ) ∧ (⌊width⌋₊ : ℝ) ≤ width := by
  exact floor_window_bounds _ (higher_typeI_window_scale_lower degree hdegree scale cutoff
    hscale hcutoff hcutoffScale multiplier hmultiplier hmultiplierCutoff)

end

end GelfondSarnak.GRH
