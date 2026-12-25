import GelfondSarnak.Power.ScaledFinitePowerCombination
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

/-! # The actual derivative order selected by the finite power amplitude

The logarithmic amplitude, its ceiling order and its residual exponent are explicit functions of the
supplied scale and amplitude. One fixed upper derivative constant covers all orders before this
choice is made.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. The actual
logarithmic size of the supplied amplitude at the original scale. -/
def finitePowerAmplitudeExponent (Y W : ℝ) : ℝ := Real.log W / Real.log Y

/-- Paper: b:sp-analytic. The derivative
order is exactly the ceiling prescribed by the actual amplitude. -/
def finitePowerDerivativeOrder (Y W : ℝ) : ℕ :=
  ⌈finitePowerAmplitudeExponent Y W + 1 / 4⌉₊

/-- Paper: b:sp-analytic. The actual
derivative exponent retains the full defect of the original ceiling. -/
def finitePowerDerivativeAlpha (Y W : ℝ) : ℝ :=
  (finitePowerDerivativeOrder Y W : ℝ) - finitePowerAmplitudeExponent Y W

/-- Paper: b:sp-analytic. The logarithmic
amplitude exponent recovers exactly the supplied positive amplitude. -/
theorem finitePowerAmplitude_rpow {Y W : ℝ} (hY : 1 < Y) (hW : 0 < W) :
    W = Y ^ finitePowerAmplitudeExponent Y W := by
  symm
  simpa only [finitePowerAmplitudeExponent, Real.logb] using
    Real.rpow_logb (zero_lt_one.trans hY) hY.ne' hW

/-- Paper: b:sp-analytic. The genuine
large-amplitude lower bound puts the actual logarithmic exponent above one half. -/
theorem finitePowerAmplitudeExponent_gt_half {Y W : ℝ} (hY : 1 < Y)
    (hW : Y ^ (1 / 2 : ℝ) < W) :
    (1 / 2 : ℝ) < finitePowerAmplitudeExponent Y W := by
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hYpos (1 / 2 : ℝ)) hW
  rw [Real.log_rpow hYpos] at hlog
  exact (lt_div_iff₀ (Real.log_pos hY)).mpr hlog

/-- Paper: b:sp-analytic. The exact
amplitude window gives the original lower and upper logarithmic exponents. -/
theorem finitePowerAmplitudeExponent_bounds {r : ℕ} {Y W : ℝ}
    (hY : 1 < Y) (hWlower : Y ^ (1 / 2 : ℝ) < W)
    (hWupper : W ≤ Y ^ ((r : ℝ) - 1)) :
    (1 / 2 : ℝ) < finitePowerAmplitudeExponent Y W ∧
      finitePowerAmplitudeExponent Y W ≤ (r : ℝ) - 1 := by
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hWpos : 0 < W := (Real.rpow_pos_of_pos hYpos (1 / 2 : ℝ)).trans hWlower
  have hlog := Real.log_le_log hWpos hWupper
  rw [Real.log_rpow hYpos] at hlog
  exact ⟨finitePowerAmplitudeExponent_gt_half hY hWlower,
    (div_le_iff₀ (Real.log_pos hY)).mpr hlog⟩

/-- Paper: b:sp-analytic. The actual
ceiling order lies between one and the fixed maximum, and its true
residual exponent lies in the original half-open range. -/
theorem finitePowerDerivativeOrder_bounds {r : ℕ} {Y W : ℝ}
    (hr : 2 ≤ r) (hY : 1 < Y) (hWlower : Y ^ (1 / 2 : ℝ) < W)
    (hWupper : W ≤ Y ^ ((r : ℝ) - 1)) :
    1 ≤ finitePowerDerivativeOrder Y W ∧ finitePowerDerivativeOrder Y W ≤ r ∧
      (1 / 4 : ℝ) ≤ finitePowerDerivativeAlpha Y W ∧
      finitePowerDerivativeAlpha Y W < (5 / 4 : ℝ) := by
  have hv := finitePowerAmplitudeExponent_bounds hY hWlower hWupper
  have hpositive : 0 < finitePowerAmplitudeExponent Y W + 1 / 4 := by linarith [hv.1]
  have hkpositive : 0 < finitePowerDerivativeOrder Y W := Nat.ceil_pos.mpr hpositive
  have hkupper : finitePowerDerivativeOrder Y W ≤ r :=
    Nat.ceil_le.mpr (by linarith [hv.2])
  have hceilingLower : finitePowerAmplitudeExponent Y W + 1 / 4 ≤
      (finitePowerDerivativeOrder Y W : ℝ) := Nat.le_ceil _
  have hceilingUpper : (finitePowerDerivativeOrder Y W : ℝ) <
      finitePowerAmplitudeExponent Y W + 1 / 4 + 1 := Nat.ceil_lt_add_one hpositive.le
  refine ⟨by omega, hkupper, ?_, ?_⟩ <;>
    unfold finitePowerDerivativeAlpha <;> linarith

/-- Paper: b:sp-analytic. The natural
power at the original upper amplitude boundary is exactly its real-power form. -/
theorem finitePowerAmplitude_upper_power {r : ℕ} (hr : 1 ≤ r) (Y : ℝ) :
    Y ^ (r - 1) = Y ^ ((r : ℝ) - 1) := by
  rw [← Real.rpow_natCast]
  congr 1
  rw [Nat.cast_sub hr, Nat.cast_one]

/-- Paper: b:sp-analytic. The same actual
ceiling conclusion accepts the original natural-power amplitude cap directly. -/
theorem finitePowerDerivativeOrder_bounds_nat {r : ℕ} {Y W : ℝ}
    (hr : 2 ≤ r) (hY : 1 < Y) (hWlower : Y ^ (1 / 2 : ℝ) < W)
    (hWupper : W ≤ Y ^ (r - 1)) :
    1 ≤ finitePowerDerivativeOrder Y W ∧ finitePowerDerivativeOrder Y W ≤ r ∧
      (1 / 4 : ℝ) ≤ finitePowerDerivativeAlpha Y W ∧
      finitePowerDerivativeAlpha Y W < (5 / 4 : ℝ) := by
  apply finitePowerDerivativeOrder_bounds hr hY hWlower
  simpa only [finitePowerAmplitude_upper_power (by omega : 1 ≤ r) Y] using hWupper

/-- Paper: b:sp-analytic. The actual
selected derivative scale is exactly Y^(-alpha), retaining the original
natural power in the derivative denominator. -/
theorem finitePowerDerivative_scale {Y W : ℝ} (hY : 1 < Y) (hW : 0 < W) :
    W / Y ^ finitePowerDerivativeOrder Y W = Y ^ (-finitePowerDerivativeAlpha Y W) := by
  calc
    W / Y ^ finitePowerDerivativeOrder Y W =
        Y ^ finitePowerAmplitudeExponent Y W / Y ^ finitePowerDerivativeOrder Y W :=
      congrArg (fun value => value / Y ^ finitePowerDerivativeOrder Y W)
        (finitePowerAmplitude_rpow hY hW)
    _ = Y ^ (finitePowerAmplitudeExponent Y W - (finitePowerDerivativeOrder Y W : ℝ)) := by
      rw [Real.rpow_sub (zero_lt_one.trans hY), Real.rpow_natCast]
    _ = Y ^ (-finitePowerDerivativeAlpha Y W) := by
      congr 1
      unfold finitePowerDerivativeAlpha
      ring

/-- Paper: b:sp-analytic. If the actual
ceiling selects the first derivative, the original large-amplitude
condition improves its residual exponent to strictly less than one half. -/
theorem finitePowerDerivativeAlpha_lt_half_of_order_one {Y W : ℝ}
    (hY : 1 < Y) (hWlower : Y ^ (1 / 2 : ℝ) < W)
    (hk : finitePowerDerivativeOrder Y W = 1) :
    finitePowerDerivativeAlpha Y W < (1 / 2 : ℝ) := by
  have hv := finitePowerAmplitudeExponent_gt_half hY hWlower
  unfold finitePowerDerivativeAlpha
  rw [hk, Nat.cast_one]
  linarith

/-- Paper: b:sp-analytic. One fixed
constant covers the entire finite derivative family before any amplitude,
scale or actual logarithmic order is supplied. -/
def finitePowerAllDerivativeUpperConstant (c : ℝ) (s r : ℕ) : ℝ :=
  1 + ∑ k : Fin (r + 1), finitePowerDerivativeUpperConstant c s k.val

/-- Paper: b:sp-analytic. The fixed
common derivative constant is positive, including the empty amplitude family. -/
theorem finitePowerAllDerivativeUpperConstant_pos (c : ℝ) (s r : ℕ) :
    0 < finitePowerAllDerivativeUpperConstant c s r := by
  have hsum : 0 ≤ ∑ k : Fin (r + 1), finitePowerDerivativeUpperConstant c s k.val :=
    Finset.sum_nonneg (fun k _ => (finitePowerDerivativeUpperConstant_pos c s k.val).le)
  unfold finitePowerAllDerivativeUpperConstant
  linarith

/-- Paper: b:sp-analytic. Each actual
order at most r is bounded by the already fixed common derivative constant. -/
theorem finitePowerDerivativeUpperConstant_le_all (c : ℝ) (s r k : ℕ) (hk : k ≤ r) :
    finitePowerDerivativeUpperConstant c s k ≤ finitePowerAllDerivativeUpperConstant c s r := by
  have hsum : finitePowerDerivativeUpperConstant c s k ≤
      ∑ j : Fin (r + 1), finitePowerDerivativeUpperConstant c s j.val :=
    Finset.single_le_sum (fun j _ => (finitePowerDerivativeUpperConstant_pos c s j.val).le)
      (Finset.mem_univ (⟨k, by omega⟩ : Fin (r + 1)))
  unfold finitePowerAllDerivativeUpperConstant
  linarith

/-- Paper: b:sp-analytic. Every genuine
derivative in the actual finite order family uses the same fixed constant
on the original box, without changing its amplitudes or scale. -/
theorem scaledFinitePowerJet_abs_bound_all (c : ℝ) (s r k : ℕ) (hk : k ≤ r)
    (amplitude : Fin s → ℝ) {Y W x : ℝ} (hY : 0 < Y) (hW : 0 ≤ W)
    (hamplitude : ∀ index, |amplitude index| ≤ W)
    (hxlow : Y ≤ x) (hxhigh : x ≤ 3 * Y) :
    |scaledFinitePowerJet c amplitude Y k x| ≤
      finitePowerAllDerivativeUpperConstant c s r * W / Y ^ k := by
  exact (scaledFinitePowerJet_abs_bound c s k amplitude hY hW hamplitude hxlow hxhigh).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (finitePowerDerivativeUpperConstant_le_all c s r k hk) hW)
      (pow_nonneg hY.le k))

end GelfondSarnak.PowerTransfer
