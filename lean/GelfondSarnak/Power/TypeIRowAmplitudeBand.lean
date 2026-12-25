import GelfondSarnak.Power.TypeIRowCoefficientBounds
import GelfondSarnak.Parameters.PowerBudgets

/-! # The actual Type-I coefficient amplitude band

The original scale exponent stays in its fixed degree gap. The true
modulus and true integer frequency cutoff consume at most half that gap.
The fixed coefficient constants are then absorbed uniformly before the
moving multiplier, scale ratio, modulus and frequency are supplied.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-powerscales, b:sp-adm. The actual Type-I coefficients
satisfy the genuine analytic amplitude band after the original modulus
and frequency exponents are inserted. The threshold is chosen before
all moving original data; no amplitude-band hypothesis remains. -/
theorem eventually_typeIPowerAmplitude_band {c scale v : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hscale : scale ≠ 0) (hv : 0 < v)
    (s r : ℕ) (hs : 0 < s) (hr : s + 1 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X multiplier modulus rho : ℝ) (frequency : Fin s → ℤ),
      X = Y ^ rho → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      (s : ℝ) + v ≤ c * rho → c * rho ≤ (s : ℝ) + 1 - v →
      1 ≤ modulus → modulus ≤ Y ^ (v / 2) →
      frequency ≠ 0 → (∀ index, |(frequency index : ℝ)| ≤ Y ^ (v / 2)) →
      1 ≤ finitePowerAmplitude hs
        (typeIPowerRowAmplitude c scale modulus Y multiplier frequency) ∧
      finitePowerAmplitude hs
        (typeIPowerRowAmplitude c scale modulus Y multiplier frequency) ≤ Y ^ (r - 1) := by
  let lower := typeIPowerCoefficientLower c scale s
  let upper := typeIPowerCoefficientUpper c scale s
  have hlower : 0 < lower := typeIPowerCoefficientLower_pos hc hscale s
  have hupper : 0 ≤ upper := by
    unfold upper typeIPowerCoefficientUpper
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (typeIPowerBinomialUpper_pos c s).le)
      (quarterPowerUpper_pos c).le
  have hvhalf : 0 < v / 2 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_rpow_le_const_mul_rpow hlower hvhalf,
    Parameters.eventually_const_mul_rpow_le upper
      (show (s : ℝ) - v / 2 < (s : ℝ) by linarith)] with Y hY hlowerBudget hupperBudget
  intro X multiplier modulus rho frequency hscaleXY hmultiplier hellLow hellHigh
    hgapLow hgapHigh hmodulusLow hmodulusHigh hfrequency hcutoff
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hmodulus : 0 < modulus := zero_lt_one.trans_le hmodulusLow
  have hbound := typeIPowerAmplitude_bounds (scale := scale) hs hc frequency hfrequency
    (Real.rpow_nonneg hYpos.le (v / 2)) hY hmultiplier hmodulus hscaleXY
    hellLow hellHigh hcutoff
  have hlowPower : Y ^ v ≤ Y ^ (c * rho - (s : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hhighPower : Y ^ (c * rho - 1) ≤ Y ^ ((s : ℝ) - v) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hhalfPower : Y ^ v / Y ^ (v / 2) = Y ^ (v / 2) := by
    rw [← Real.rpow_sub hYpos]
    congr 1
    ring
  have hproductPower : Y ^ (v / 2) * Y ^ ((s : ℝ) - v) = Y ^ ((s : ℝ) - v / 2) := by
    rw [← Real.rpow_add hYpos]
    congr 1
    ring
  constructor
  · have hbudget : (1 : ℝ) ≤ lower * Y ^ (v / 2) := by
      simpa only [Real.rpow_zero] using hlowerBudget
    calc
      1 ≤ lower * Y ^ (v / 2) := hbudget
      _ = (lower * Y ^ v) / Y ^ (v / 2) := by rw [mul_div_assoc, hhalfPower]
      _ ≤ (lower * Y ^ v) / modulus :=
        div_le_div_of_nonneg_left (mul_nonneg hlower.le (Real.rpow_nonneg hYpos.le _))
          hmodulus hmodulusHigh
      _ ≤ lower * Y ^ (c * rho - (s : ℝ)) / modulus :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlowPower hlower.le) hmodulus.le
      _ ≤ _ := hbound.1
  · calc
      _ ≤ Y ^ (v / 2) * upper * Y ^ (c * rho - 1) / modulus := hbound.2
      _ ≤ Y ^ (v / 2) * upper * Y ^ (c * rho - 1) / 1 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hmodulusLow
      _ = upper * (Y ^ (v / 2) * Y ^ (c * rho - 1)) := by ring
      _ ≤ upper * (Y ^ (v / 2) * Y ^ ((s : ℝ) - v)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hhighPower (Real.rpow_nonneg hYpos.le _)) hupper
      _ = upper * Y ^ ((s : ℝ) - v / 2) := by rw [hproductPower]
      _ ≤ Y ^ (s : ℝ) := hupperBudget
      _ ≤ Y ^ (r - 1) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hY
        exact_mod_cast (show s ≤ r - 1 by omega)

/-- Paper: b:sp-analytic, b:sp-adm. Every positive small exponent
uses the same actual Type-I amplitude band. The lower band is obtained
from the proved bound W>=1 and does not require a tau-dependent threshold. -/
theorem eventually_typeIPowerAmplitude_counting_band {c scale v : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hscale : scale ≠ 0) (hv : 0 < v)
    (s r : ℕ) (hs : 0 < s) (hr : s + 1 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X multiplier modulus rho tau : ℝ) (frequency : Fin s → ℤ),
      X = Y ^ rho → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      (s : ℝ) + v ≤ c * rho → c * rho ≤ (s : ℝ) + 1 - v →
      1 ≤ modulus → modulus ≤ Y ^ (v / 2) →
      frequency ≠ 0 → (∀ index, |(frequency index : ℝ)| ≤ Y ^ (v / 2)) → 0 < tau →
      Y ^ (-(tau / 3)) ≤ finitePowerAmplitude hs
        (typeIPowerRowAmplitude c scale modulus Y multiplier frequency) ∧
      finitePowerAmplitude hs
        (typeIPowerRowAmplitude c scale modulus Y multiplier frequency) ≤ Y ^ (r - 1) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_typeIPowerAmplitude_band hc hscale hv s r hs hr] with Y hY hband
  intro X multiplier modulus rho tau frequency hscaleXY hmultiplier hellLow hellHigh
    hgapLow hgapHigh hmodulusLow hmodulusHigh hfrequency hcutoff htau
  have h := hband X multiplier modulus rho frequency hscaleXY hmultiplier hellLow hellHigh
    hgapLow hgapHigh hmodulusLow hmodulusHigh hfrequency hcutoff
  have hsmall : Y ^ (-(tau / 3)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hY
      (show -(tau / 3) ≤ 0 by linarith)
  exact ⟨hsmall.trans h.1, h.2⟩

end GelfondSarnak.PowerTransfer
