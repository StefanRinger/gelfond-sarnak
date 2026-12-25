import GelfondSarnak.Power.OriginalShiftedPowerApproximation
import GelfondSarnak.Power.FinitePowerLargeCounting

/-! # Genuine uniform floor-boundary counts for original growing positions

The shift is the actual original position divided by its original
multiplier, chosen after the threshold. The true outer Taylor expansion,
its actual coefficient maximum and the proved closed-circle Fourier
count are composed on the unchanged original integer centers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter Set

namespace GelfondSarnak.PowerTransfer

private theorem original_shifted_exponent_nonintegral {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) :
    c + 1 ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨integer, hinteger⟩
  apply hc
  refine ⟨integer - 1, ?_⟩
  push_cast
  linarith

/-- Paper: b:sp-pbox, b:sp-analytic. The actual growing-position
phase satisfies the complete original closed-circle count. The threshold
precedes X, rho, the multiplier, the original position, the integer
sample and the circle radius. -/
theorem eventually_original_shifted_power_radius_count {c scale epsilon rhoUpper gain : ℝ}
    (hc : 1 < c) (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (hscale : 0 < scale) (hepsilon : epsilon < 1) (hgain : 0 < gain)
    (r : ℕ) (hr : 2 ≤ r) (horders : ⌊c⌋₊ + 1 ≤ r)
    (hdegree : c * rhoUpper < (r : ℝ) - 1)
    (herrorBudget : c - (⌊c⌋₊ + 1 : ℕ) + epsilon * ((⌊c⌋₊ + 1 : ℕ) : ℝ) + gain < 0) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho multiplier position : ℝ) (sample : Finset ℤ) (radius : ℝ),
      X = Y ^ rho → 1 ≤ rho → rho ≤ rhoUpper → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 → |position| ≤ X ^ epsilon →
      Set.OrdConnected (sample : Set ℤ) →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) → 0 ≤ radius →
      ((sample.filter (fun n : ℤ =>
        circleNorm (scale * (multiplier * (n : ℝ) + position) ^ c) ≤ radius)).card : ℝ) / Y ≤
        4 * (radius + Y ^ (-gain)) +
          (9 + finitePowerLargeAmplitudeConstant (c + 1) (⌊c⌋₊ + 1) r) *
            Y ^ (-(2 * largeDerivativeKappa r)) := by
  have hcnext := original_shifted_exponent_nonintegral hnonintegral
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_originalShiftedPowerAmplitude_band hc hscale hepsilon.le ⌊c⌋₊ r hr hdegree,
    eventually_original_shifted_power_approximation c scale ⌊c⌋₊ hepsilon hgain herrorBudget,
    eventually_finitePower_large_radius_count hcnext (⌊c⌋₊ + 1) r
      (by omega) horders hr] with Y hY hamplitude happroximation hcount
  intro X rho multiplier position sample radius hscaleEq hrhoLow hrhoHigh hmultiplier
    hellLow hellHigh hposition horiginal hbox hradius
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  let amplitude := originalShiftedPowerAmplitude c scale ⌊c⌋₊ Y multiplier position
  let W := finitePowerAmplitude (Nat.succ_pos ⌊c⌋₊) amplitude
  let actual : ℤ → ℝ := fun n => scale * (multiplier * (n : ℝ) + position) ^ c
  let approximation : ℤ → ℝ := fun n => scaledFinitePowerJet (c + 1) amplitude Y 0 n
  have hband := hamplitude X rho multiplier position hscaleEq hrhoLow hrhoHigh
    hmultiplier hellLow hellHigh hposition
  have herror (n : ℤ) (hn : n ∈ sample) : |actual n - approximation n| ≤ Y ^ (-gain) := by
    have hx := hbox n hn
    have hxlow : Y ≤ (n : ℝ) := by
      simpa only [one_mul] using (le_div_iff₀ hYpos).mp hx.1
    have hxhigh : (n : ℝ) ≤ 3 * Y := (div_le_iff₀ hYpos).mp hx.2
    exact happroximation X rho multiplier position n hscaleEq hrhoLow hmultiplier
      hellLow hellHigh hposition hxlow hxhigh
  have hsubset := (original_error_closed_circle_inclusions sample actual approximation
    (radius := radius) herror).1
  have hcard : ((sample.filter (fun n => circleNorm (actual n) ≤ radius)).card : ℝ) ≤
      ((sample.filter (fun n => circleNorm (approximation n) ≤ radius + Y ^ (-gain))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have htrue := hcount amplitude sample W (radius + Y ^ (-gain)) horiginal hband.1 hband.2
    (abs_le_finitePowerAmplitude (Nat.succ_pos ⌊c⌋₊) amplitude)
    (finitePowerAmplitude_attained (Nat.succ_pos ⌊c⌋₊) amplitude) hbox
    (add_nonneg hradius (Real.rpow_nonneg hYpos.le _))
  exact (div_le_div_of_nonneg_right hcard hYpos.le).trans htrue

/-- The actual closed-circle counting constant, including the true Taylor-radius enlargement. -/
def originalShiftedPowerCountConstant (c : ℝ) (r : ℕ) : ℝ :=
  17 + finitePowerLargeAmplitudeConstant (c + 1) (⌊c⌋₊ + 1) r

/-- Paper: b:sp-pbox, b:sp-analytic. The original shifted-power
boundary constant is strictly positive before all moving data. -/
theorem originalShiftedPowerCountConstant_pos (c : ℝ) (r : ℕ) :
    0 < originalShiftedPowerCountConstant c r := by
  unfold originalShiftedPowerCountConstant
  have h := finitePowerLargeAmplitudeConstant_pos (c + 1) (⌊c⌋₊ + 1) r
  linarith

/-- Paper: b:sp-pbox, b:sp-analytic. The genuine original centers
near an integer have the paper's power-saving bound uniformly for the
growing original positions. The same threshold also precedes tau; the
actual Taylor reserve bounds tau explicitly. Both closed endpoints and
the unchanged original denominator Y are retained. -/
theorem eventually_original_shifted_power_near_integer_count {c scale epsilon rhoUpper gain : ℝ}
    (hc : 1 < c) (hnonintegral : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (hscale : 0 < scale) (hepsilon : epsilon < 1) (hgain : 0 < gain)
    (r : ℕ) (hr : 2 ≤ r) (horders : ⌊c⌋₊ + 1 ≤ r)
    (hdegree : c * rhoUpper < (r : ℝ) - 1)
    (herrorBudget : c - (⌊c⌋₊ + 1 : ℕ) + epsilon * ((⌊c⌋₊ + 1 : ℕ) : ℝ) + gain < 0) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho multiplier position : ℝ) (sample : Finset ℤ) (tau : ℝ),
      X = Y ^ rho → 1 ≤ rho → rho ≤ rhoUpper → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 → |position| ≤ X ^ epsilon →
      Set.OrdConnected (sample : Set ℤ) →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) →
      0 < tau → tau < largeDerivativeKappa r / 100 → tau ≤ gain →
      ((sample.filter (fun n : ℤ =>
        circleNorm (scale * (multiplier * (n : ℝ) + position) ^ c) ≤ Y ^ (-tau))).card : ℝ) / Y ≤
        originalShiftedPowerCountConstant c r * Y ^ (-(tau / (4 * (r : ℝ)))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_original_shifted_power_radius_count hc hnonintegral hscale hepsilon hgain
      r hr horders hdegree herrorBudget] with Y hY hcount
  intro X rho multiplier position sample tau hscaleEq hrhoLow hrhoHigh hmultiplier
    hellLow hellHigh hposition horiginal hbox htau htauUpper htauGain
  have hYnonneg : 0 ≤ Y := zero_le_one.trans hY
  have hfit := finitePower_counting_tau_bounds hr htau htauUpper
  have hradius : Y ^ (-tau) ≤ Y ^ (-(tau / (4 * (r : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le hY (neg_le_neg hfit.2.1)
  have htaylor : Y ^ (-gain) ≤ Y ^ (-(tau / (4 * (r : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le hY (neg_le_neg (hfit.2.1.trans htauGain))
  have hfourier : Y ^ (-(2 * largeDerivativeKappa r)) ≤ Y ^ (-(tau / (4 * (r : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le hY (neg_le_neg hfit.2.2)
  have hactual := hcount X rho multiplier position sample (Y ^ (-tau)) hscaleEq hrhoLow hrhoHigh
    hmultiplier hellLow hellHigh hposition horiginal hbox (Real.rpow_nonneg hYnonneg _)
  have hC : 0 ≤ 9 + finitePowerLargeAmplitudeConstant (c + 1) (⌊c⌋₊ + 1) r := by
    have h := finitePowerLargeAmplitudeConstant_pos (c + 1) (⌊c⌋₊ + 1) r
    linarith
  apply hactual.trans
  calc
    _ ≤ 4 * (Y ^ (-(tau / (4 * (r : ℝ)))) + Y ^ (-(tau / (4 * (r : ℝ))))) +
        (9 + finitePowerLargeAmplitudeConstant (c + 1) (⌊c⌋₊ + 1) r) *
          Y ^ (-(tau / (4 * (r : ℝ)))) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hradius htaylor) (by norm_num))
        (mul_le_mul_of_nonneg_left hfourier hC)
    _ = _ := by unfold originalShiftedPowerCountConstant; ring

end GelfondSarnak.PowerTransfer
