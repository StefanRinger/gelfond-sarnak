module

public import GelfondSarnak.Transfer.PolynomialScaleWindows

@[expose] public section

/-! # The original factor-four bilinear ranges imply every local scale range -/

set_option autoImplicit false

namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters

/-- Paper: b:sp-bil. Both original factor-four endpoints lie inside the slightly enlarged pure-power
range. -/
theorem eventually_original_bilinear_ranges {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ,
      X ^ b / 4 ≤ Y → Y ≤ 4 * X ^ (1 - b) →
        X ^ (b / 2) ≤ Y ∧ Y ≤ X ^ (1 - b / 2) := by
  filter_upwards [eventually_rpow_le_const_mul_rpow (by norm_num : (0 : ℝ) < 1 / 4)
      (by linarith : b / 2 < b),
    eventually_const_mul_rpow_le 4 (by linarith : 1 - b < 1 - b / 2)] with X hlower hupper
  intro Y hYlow hYhigh
  refine ⟨?_, hYhigh.trans hupper⟩
  apply le_trans _ hYlow
  simpa only [div_eq_mul_inv, mul_comm, one_mul] using hlower

/-- Paper: b:mb-scalechecks. The exact original Type-II rectangle supplies both pure-power ranges
and the full upper-test length at N=Y^zeta. -/
theorem eventually_original_typeII_scalechecks {b zeta C : ℝ}
    (hb : 0 < b) (hzeta : 0 < zeta) (hC : 0 < C)
    (hsmall : zeta ≤ b / (20000 * C)) :
    ∀ᶠ X : ℝ in atTop, ∀ M Y : ℝ,
      X ^ b / 4 ≤ M → M ≤ 4 * X ^ (1 - b) →
      X ^ b / 4 ≤ Y → Y ≤ 4 * X ^ (1 - b) →
      X ^ (b / 2) ≤ M ∧ M ≤ X ^ (1 - b / 2) ∧
      X ^ (b / 2) ≤ Y ∧ Y ≤ X ^ (1 - b / 2) ∧
      (Y ^ zeta) ^ (5000 * C) ≤ M := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_original_bilinear_ranges hb,
    eventually_typeII_polynomial_scalecheck hb hzeta hC hsmall] with X hX hrange hlength
  intro M Y hMlow hMhigh hYlow hYhigh
  obtain ⟨hMpureLow, hMpureHigh⟩ := hrange M hMlow hMhigh
  obtain ⟨hYpureLow, hYpureHigh⟩ := hrange Y hYlow hYhigh
  refine ⟨hMpureLow, hMpureHigh, hYpureLow, hYpureHigh, hlength M Y hMlow ?_ ?_⟩
  · exact (Real.rpow_nonneg (zero_le_one.trans hX) _).trans hYpureLow
  · apply hYhigh.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hh := Real.rpow_le_rpow_of_exponent_le hX (show 1 - b ≤ 1 by linarith)
    simpa only [Real.rpow_one] using hh

/-- Paper: b:sp-bil, b:mb-scalechecks. The original Type-I inner range also meets the common
pure-power lower range used for position and top-window bounds. -/
theorem typeI_inner_scale_common_range {X m b : ℝ} (hX : 1 ≤ X) (hm : 1 ≤ m)
    (hb : b ≤ 1 / 4) (hmupper : m ≤ X ^ (2 * b)) :
    X ^ (b / 2) ≤ X / m :=
  (Real.rpow_le_rpow_of_exponent_le hX (by linarith : b / 2 ≤ 1 / 2)).trans
    (typeI_inner_scale_lower hX hm hb hmupper)

end
end GelfondSarnak.Transfer
