import GelfondSarnak.Power.PowerJet

/-! # Actual real powers on a fixed positive multiplier box -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-powerscales. Every real power on a positive interval
lies between the two actual endpoint powers, for either exponent sign. -/
theorem rpow_between_positive_endpoints {first last x : ℝ}
    (hfirst : 0 < first) (hxlow : first ≤ x) (hxhigh : x ≤ last) (exponent : ℝ) :
    min (first ^ exponent) (last ^ exponent) ≤ x ^ exponent ∧
      x ^ exponent ≤ max (first ^ exponent) (last ^ exponent) := by
  have hx : 0 < x := hfirst.trans_le hxlow
  by_cases he : 0 ≤ exponent
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hfirst.le hxlow he),
      (Real.rpow_le_rpow hx.le hxhigh he).trans (le_max_right _ _)⟩
  · have he' : exponent ≤ 0 := le_of_not_ge he
    exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hx hxhigh he'),
      (Real.rpow_le_rpow_of_nonpos hfirst hxlow he').trans (le_max_left _ _)⟩

/-- The fixed positive lower multiplier factor on the original quarter-to-four box. -/
def quarterPowerLower (exponent : ℝ) : ℝ := min ((1 / 4 : ℝ) ^ exponent) ((4 : ℝ) ^ exponent)

/-- The fixed positive upper multiplier factor on the original quarter-to-four box. -/
def quarterPowerUpper (exponent : ℝ) : ℝ := max ((1 / 4 : ℝ) ^ exponent) ((4 : ℝ) ^ exponent)

/-- Paper: b:sp-powerscales. The original fixed lower multiplier
factor is strictly positive for every fixed real exponent. -/
theorem quarterPowerLower_pos (exponent : ℝ) : 0 < quarterPowerLower exponent := by
  exact lt_min (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) exponent)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) exponent)

/-- Paper: b:sp-powerscales. The original fixed upper multiplier
factor is strictly positive for every fixed real exponent. -/
theorem quarterPowerUpper_pos (exponent : ℝ) : 0 < quarterPowerUpper exponent :=
  (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) exponent).trans_le (le_max_left _ _)

/-- Paper: b:sp-powerscales. The actual normalized original
multiplier has its fixed two-sided power bound on the original box. -/
theorem rpow_quarter_box {x : ℝ} (hxlow : (1 / 4 : ℝ) ≤ x) (hxhigh : x ≤ 4)
    (exponent : ℝ) : quarterPowerLower exponent ≤ x ^ exponent ∧
      x ^ exponent ≤ quarterPowerUpper exponent :=
  rpow_between_positive_endpoints (by norm_num : (0 : ℝ) < 1 / 4) hxlow hxhigh exponent

end GelfondSarnak.PowerTransfer
