import GelfondSarnak.Power.FinitePowerSmallCounting
import GelfondSarnak.Power.FinitePowerLargeCounting
import GelfondSarnak.Power.AmplitudeMaximum

/-! # The actual finite-power near-integer count across both amplitude ranges

The same original signed integer sample is used in both cases. The split
is made at its actual coefficient amplitude `Y^(1/2)`. The small-amplitude
count and the proved original Fourier count share one fixed constant and
one threshold chosen before the small exponent and all moving data.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter Set

namespace GelfondSarnak.PowerTransfer

/-- The fixed common constant for the two actual amplitude ranges. -/
def finitePowerCountConstant (c : ℝ) (s r : ℕ) : ℝ :=
  max (finitePowerSmallCountConstant c s r) (finitePowerLargeCountConstant c s r)

/-- Paper: b:sp-analytic. The common
counting constant is positive and independent of all original moving data. -/
theorem finitePowerCountConstant_pos (c : ℝ) (s r : ℕ) :
    0 < finitePowerCountConstant c s r :=
  (finitePowerLargeCountConstant_pos c s r).trans_le (le_max_right _ _)

/-- Paper: b:sp-analytic. Actual finite
power phases satisfy the full near-integer estimate throughout the stated
coefficient-amplitude window. The same original sample and denominator
are retained in both the small and large cases. The threshold precedes
tau, all amplitudes and every finite original integer interval. -/
theorem eventually_finitePower_near_integer_count {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s r : ℕ)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : Fin s → ℝ) (sample : Finset ℤ) (W tau : ℝ),
      Set.OrdConnected (sample : Set ℤ) →
      0 < tau → tau < largeDerivativeKappa r / 100 →
      Y ^ (-(tau / 3)) ≤ W → W ≤ Y ^ (r - 1) →
      (∀ index, |amplitude index| ≤ W) → (∃ index, |amplitude index| = W) →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) →
      ((sample.filter (fun n : ℤ =>
        circleNorm (scaledFinitePowerJet c amplitude Y 0 n) ≤ Y ^ (-tau))).card : ℝ) / Y ≤
        finitePowerCountConstant c s r * Y ^ (-(tau / (4 * (r : ℝ)))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_finitePower_large_amplitude_near_integer_count hc s r hs hsr hr]
      with Y hY hlarge
  intro amplitude sample W tau horiginal htau htauUpper hWlower hWupper
    hamplitude hmaximum hbox
  have hsaving : 0 ≤ Y ^ (-(tau / (4 * (r : ℝ)))) :=
    Real.rpow_nonneg (zero_le_one.trans hY) _
  by_cases hsmall : W ≤ Y ^ (1 / 2 : ℝ)
  · have h := finitePower_small_amplitude_near_integer_count hc hs hsr amplitude
      sample horiginal hY htau (finitePower_counting_tau_bounds hr htau htauUpper).1
      hWlower hsmall hamplitude hmaximum hbox
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsaving)
  · have h := hlarge amplitude sample W tau horiginal htau htauUpper
      (lt_of_not_ge hsmall) hWupper hamplitude hmaximum hbox
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsaving)

/-- Paper: b:sp-analytic. The final
count uses the literal maximum of the original coefficients. Only its
genuine amplitude band remains in the input. -/
theorem eventually_finitePower_near_integer_count_actual_maximum {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s r : ℕ)
    (hs : 0 < s) (hsr : s ≤ r) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : Fin s → ℝ) (sample : Finset ℤ) (tau : ℝ),
      Set.OrdConnected (sample : Set ℤ) →
      0 < tau → tau < largeDerivativeKappa r / 100 →
      Y ^ (-(tau / 3)) ≤ finitePowerAmplitude hs amplitude →
      finitePowerAmplitude hs amplitude ≤ Y ^ (r - 1) →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) →
      ((sample.filter (fun n : ℤ =>
        circleNorm (scaledFinitePowerJet c amplitude Y 0 n) ≤ Y ^ (-tau))).card : ℝ) / Y ≤
        finitePowerCountConstant c s r * Y ^ (-(tau / (4 * (r : ℝ)))) := by
  filter_upwards [eventually_finitePower_near_integer_count hc s r (by omega) hsr hr]
    with Y hY
  intro amplitude sample tau horiginal htau htauUpper hWlower hWupper hbox
  exact hY amplitude sample (finitePowerAmplitude hs amplitude) tau horiginal
    htau htauUpper hWlower hWupper (abs_le_finitePowerAmplitude hs amplitude)
    (finitePowerAmplitude_attained hs amplitude) hbox

end GelfondSarnak.PowerTransfer
