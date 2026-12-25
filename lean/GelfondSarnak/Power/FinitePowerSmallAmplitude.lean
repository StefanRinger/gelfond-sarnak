import GelfondSarnak.Power.FinitePowerGoodCells
import GelfondSarnak.Power.ScaledFinitePowerCombination
import GelfondSarnak.Power.SignedLevelCounting

/-!
# Actual first-derivative level counting on the original good pieces

The derivative lower bound comes from the real good-cell condition and the
upper bound from the proved finite-power jet estimate. The original integer
sample and the original real interval remain unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. On one actual signed good interval,
the original scaled derivative has its true lower and upper bounds.
The factor `1/Y` is obtained from the actual derivative chain. -/
theorem finitePower_good_interval_first_derivative_bounds {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) {Y W w first last : ℝ}
    (hY : 0 < Y) (hW : 0 < W) (hw : 0 < w)
    (hamplitude : ∀ index, |amplitude index| ≤ W)
    (index : FinitePowerSublevelIndex c amplitude 1) (positive : Bool)
    (hgood : ∀ x ∈ Icc first last,
      x / Y ∈ finitePowerGoodCell c amplitude 1 1 3 (w * W) index positive) :
    SignedBoundsOn (scaledFinitePowerJet c amplitude Y 1) (Ioo first last)
      (w * W / Y) (finitePowerDerivativeUpperConstant c s 1 * W / Y) := by
  have hpoint (x : ℝ) (hx : x ∈ Ioo first last) :
      |scaledFinitePowerJet c amplitude Y 1 x| ≤
        finitePowerDerivativeUpperConstant c s 1 * W / Y := by
    have hbox := (hgood x ⟨hx.1.le, hx.2.le⟩).1
    have hlow : Y ≤ x := by
      simpa only [one_mul] using (le_div_iff₀ hY).mp hbox.1
    have hhigh : x ≤ 3 * Y := (div_le_iff₀ hY).mp hbox.2
    simpa only [pow_one] using scaledFinitePowerJet_abs_bound c s 1 amplitude hY hW.le
      hamplitude hlow hhigh
  cases positive with
  | true =>
      left
      intro x hx
      have hcell := hgood x ⟨hx.1.le, hx.2.le⟩
      have hpositive : w * W < finitePowerJet c amplitude 0 1 (x / Y) := by
        simpa only [ite_true] using hcell.2.2
      refine ⟨?_, (le_abs_self _).trans (hpoint x hx)⟩
      change w * W / Y ≤ finitePowerJet c amplitude 0 1 (x / Y) / Y ^ 1
      rw [pow_one]
      exact div_le_div_of_nonneg_right hpositive.le hY.le
  | false =>
      right
      intro x hx
      have hcell := hgood x ⟨hx.1.le, hx.2.le⟩
      have hnegative : finitePowerJet c amplitude 0 1 (x / Y) < -(w * W) := by
        simpa only [Bool.false_eq_true, ite_false] using hcell.2.2
      refine ⟨?_, ?_⟩
      · exact (neg_le_neg (hpoint x hx)).trans (neg_abs_le _)
      · change finitePowerJet c amplitude 0 1 (x / Y) / Y ^ 1 ≤ -(w * W / Y)
        rw [pow_one, ← neg_div]
        exact div_le_div_of_nonneg_right hnegative.le hY.le

/-- Paper: b:sp-analytic. The number of near-integer values on
one genuine good piece follows from the actual scaled power derivatives,
with the full original interval length and no change of sample mass. -/
theorem finitePower_good_piece_near_integer_count {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (sample : Finset ℤ) {Y W w first last radius : ℝ}
    (hY : 0 < Y) (hW : 0 < W) (hw : 0 < w) (hradius : 0 ≤ radius)
    (hinterval : first ≤ last)
    (hamplitude : ∀ index, |amplitude index| ≤ W)
    (hsample : ∀ n ∈ sample, (n : ℝ) ∈ Icc first last)
    (index : FinitePowerSublevelIndex c amplitude 1) (positive : Bool)
    (hgood : ∀ x ∈ Icc first last,
      x / Y ∈ finitePowerGoodCell c amplitude 1 1 3 (w * W) index positive) :
    ((sample.filter (fun n : ℤ =>
      circleNorm (scaledFinitePowerJet c amplitude Y 0 n) ≤ radius)).card : ℝ) ≤
      (finitePowerDerivativeUpperConstant c s 1 * W / Y * (last - first) +
        2 * radius + 1) * (2 * radius / (w * W / Y) + 1) := by
  have hbox := (hgood first ⟨le_rfl, hinterval⟩).1
  have hfirstY : Y ≤ first := by
    simpa only [one_mul] using (le_div_iff₀ hY).mp hbox.1
  have hfirst : 0 < first := hY.trans_le hfirstY
  exact card_near_integer_of_signed_deriv_bounds sample
    (scaledFinitePowerJet c amplitude Y) hinterval
    (div_pos (mul_pos hw hW) hY) hradius hsample
    (scaledFinitePowerJet_chain c amplitude hY 1 hfirst)
    (finitePower_good_interval_first_derivative_bounds c amplitude hY hW hw
      hamplitude index positive hgood)

end GelfondSarnak.PowerTransfer
