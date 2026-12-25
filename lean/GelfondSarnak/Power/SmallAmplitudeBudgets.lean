import GelfondSarnak.Parameters.PowerBudgets

/-! # The original small-amplitude level-counting budgets

Only real inequalities are hypotheses. The genuine level-counting factor
is first expanded with its original positive denominators, and then the
paper's amplitude, arc and derivative thresholds are substituted exactly.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. The actual
level-counting expression expands under its original ambient normalization,
with the two positive derivative denominators retained exactly. -/
theorem smallAmplitude_rational_budget {Y W span eta w C : ℝ}
    (hY : 0 < Y) (hW : 0 < W) (hw : 0 < w) (hC : 0 ≤ C)
    (heta0 : 0 ≤ eta) (heta : eta ≤ 1) (hspan : span ≤ 2 * Y) :
    ((C * W / Y * span + 2 * eta + 1) * (2 * eta / (w * W / Y) + 1)) / Y ≤
      (2 * C + 3) * ((1 + W) / Y + 2 * eta / w * (1 + 1 / W)) := by
  have hspanTerm : C * W / Y * span ≤ 2 * C * W := by
    calc
      _ ≤ C * W / Y * (2 * Y) :=
        mul_le_mul_of_nonneg_left hspan (by positivity)
      _ = _ := by field_simp [hY.ne']
  have hfirst : C * W / Y * span + 2 * eta + 1 ≤ (2 * C + 3) * (1 + W) := by
    nlinarith
  have hsecond : 0 ≤ 2 * eta / (w * W / Y) + 1 := by positivity
  calc
    _ ≤ ((2 * C + 3) * (1 + W) * (2 * eta / (w * W / Y) + 1)) / Y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfirst hsecond) hY.le
    _ = _ := by
      field_simp [hY.ne', hW.ne', hw.ne']
      ring

/-- Paper: b:sp-analytic. The actual
small-amplitude range, arc radius and removed derivative threshold give
the original power saving with a fixed constant before the amplitude. -/
theorem smallAmplitude_rpow_budget {r : ℕ} {Y W span tau C : ℝ}
    (hr : 1 ≤ r) (hY : 1 ≤ Y) (htau : 0 < tau) (htauUpper : tau ≤ 1)
    (hC : 0 ≤ C) (hWlower : Y ^ (-(tau / 3)) ≤ W)
    (hWupper : W ≤ Y ^ (1 / 2 : ℝ)) (hspan0 : 0 ≤ span) (hspan : span ≤ 2 * Y) :
    let eta := Y ^ (-tau)
    let w := Y ^ (-(tau / 4))
    ((C * W / Y * span + 2 * eta + 1) * (2 * eta / (w * W / Y) + 1)) / Y ≤
      6 * (2 * C + 3) * Y ^ (-(tau / (4 * (r : ℝ)))) := by
  dsimp only
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hWpos : 0 < W := (Real.rpow_pos_of_pos hYpos _).trans_le hWlower
  have hwpos : 0 < Y ^ (-(tau / 4)) := Real.rpow_pos_of_pos hYpos _
  have heta0 : 0 ≤ Y ^ (-tau) := Real.rpow_nonneg hYpos.le _
  have heta : Y ^ (-tau) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hY (by linarith : -tau ≤ 0)
  have hrreal : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hdelta : tau / (4 * (r : ℝ)) ≤ tau / 4 :=
    div_le_div_of_nonneg_left htau.le (by norm_num : (0 : ℝ) < 4) (by nlinarith)
  have hhalf : -(1 / 2 : ℝ) ≤ -(tau / (4 * (r : ℝ))) := by linarith
  have hsmall : -(5 * tau / 12) ≤ -(tau / (4 * (r : ℝ))) := by linarith
  have hfirst : (1 + W) / Y ≤ 2 * Y ^ (-(1 / 2 : ℝ)) := by
    have hunit : (1 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hY (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlarge : 1 + W ≤ 2 * Y ^ (1 / 2 : ℝ) := by linarith
    have hratio : Y ^ (1 / 2 : ℝ) / Y = Y ^ (-(1 / 2 : ℝ)) := by
      calc
        _ = Y ^ ((1 / 2 : ℝ) - 1) := by rw [Real.rpow_sub hYpos, Real.rpow_one]
        _ = _ := by congr 1; norm_num
    calc
      _ ≤ (2 * Y ^ (1 / 2 : ℝ)) / Y :=
        div_le_div_of_nonneg_right hlarge hYpos.le
      _ = 2 * (Y ^ (1 / 2 : ℝ) / Y) := by ring
      _ = _ := by rw [hratio]
  have hinverse : 1 / W ≤ Y ^ (tau / 3) := by
    calc
      _ ≤ 1 / Y ^ (-(tau / 3)) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hYpos _) hWlower
      _ = _ := by rw [Real.rpow_neg hYpos.le, one_div, inv_inv]
  have hunitSmall : (1 : ℝ) ≤ Y ^ (tau / 3) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hY (by positivity : 0 ≤ tau / 3)
  have hsmallFactor : 1 + 1 / W ≤ 2 * Y ^ (tau / 3) := by linarith
  have hsecond : 2 * Y ^ (-tau) / Y ^ (-(tau / 4)) * (1 + 1 / W) ≤
      4 * Y ^ (-(5 * tau / 12)) := by
    calc
      _ ≤ 2 * Y ^ (-tau) / Y ^ (-(tau / 4)) * (2 * Y ^ (tau / 3)) :=
        mul_le_mul_of_nonneg_left hsmallFactor (by positivity)
      _ = 4 * ((Y ^ (-tau) / Y ^ (-(tau / 4))) * Y ^ (tau / 3)) := by ring
      _ = _ := by
        rw [← Real.rpow_sub hYpos, ← Real.rpow_add hYpos]
        congr 2
        ring
  have hfirst' : (1 + W) / Y ≤ 2 * Y ^ (-(tau / (4 * (r : ℝ)))) :=
    hfirst.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY hhalf) (by norm_num))
  have hsecond' : 2 * Y ^ (-tau) / Y ^ (-(tau / 4)) * (1 + 1 / W) ≤
      4 * Y ^ (-(tau / (4 * (r : ℝ)))) :=
    hsecond.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY hsmall) (by norm_num))
  have hsum : (1 + W) / Y +
      2 * Y ^ (-tau) / Y ^ (-(tau / 4)) * (1 + 1 / W) ≤
      6 * Y ^ (-(tau / (4 * (r : ℝ)))) := by linarith
  have hrational := smallAmplitude_rational_budget hYpos hWpos hwpos hC heta0 heta hspan
  exact hrational.trans ((mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ 2 * C + 3)).trans_eq
    (by ring))

end GelfondSarnak.PowerTransfer
