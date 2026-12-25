import GelfondSarnak.Power.TypeIRowAmplitudeBand
import GelfondSarnak.Power.OriginalRowNonresonance

/-! # Actual Type-I power-row nonresonance from the original scale gap

The original positive Taylor columns have one h=0 row each. Their actual amplitude band is proved
from the original modulus, frequency cutoff and scale gap, then inserted in the literal bad-center
union. The column count and the analytic derivative order remain separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-rows, b:sp-adm, b:sp-powerscales, b:sp-adm.
The actual Type-I row family has a proved original bad-center count and
the genuine original row tests outside that same event. Its amplitude
band follows from the supplied original scale and frequency ranges;
no coefficient-amplitude, counting or row-nonresonance assumption remains.
One threshold precedes every moving scale, multiplier, modulus, sample,
frequency cutoff and small exponent. -/
theorem eventually_typeIPowerRows_nonresonance {c scale v : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hscale : scale ≠ 0) (hv : 0 < v)
    (s r : ℕ) (hs : 0 < s) (hr : s + 1 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X multiplier modulus rho : ℝ)
      (sample : Finset ℤ) (H : ℕ) (tau : ℝ),
      X = Y ^ rho → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      (s : ℝ) + v ≤ c * rho → c * rho ≤ (s : ℝ) + 1 - v →
      1 ≤ modulus → modulus ≤ Y ^ (v / 2) → (H : ℝ) ≤ Y ^ (v / 2) →
      Set.OrdConnected (sample : Set ℤ) →
      0 < tau → tau < largeDerivativeKappa r / 100 →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) →
      (((originalPowerRowBadCenters c scale modulus (fun _ : Fin s => multiplier)
          (fun _ => 0) (fun row => row.val + 1) sample H (Y ^ (-tau))).card : ℝ) / Y ≤
        (((2 * H + 1) ^ s : ℕ) : ℝ) * finitePowerCountConstant c s r *
          Y ^ (-(tau / (4 * (r : ℝ))))) ∧
      (∀ n ∈ sample,
        n ∉ originalPowerRowBadCenters c scale modulus (fun _ : Fin s => multiplier)
          (fun _ => 0) (fun row => row.val + 1) sample H (Y ^ (-tau)) →
        Transfer.RowNonresonance
          (fun row : Fin s => originalPowerTaylorRow c scale modulus multiplier
            0 (row.val + 1) n) (H : ℝ) (Y ^ (-tau))) := by
  filter_upwards [eventually_typeIPowerAmplitude_counting_band hc hscale hv s r hs hr,
    eventually_originalPowerRows_nonresonance_of_original_amplitude_band_with_order
      (κ := Fin s) hc s r hs (by omega) (by omega)] with Y hband hrows
  intro X multiplier modulus rho sample H tau hscaleXY hmultiplier hellLow hellHigh
    hgapLow hgapHigh hmodulusLow hmodulusHigh hH horiginal htau htauUpper hbox
  have hcolumns (frequency : Fin s → ℤ) :
      originalPowerColumnAmplitude s c scale modulus Y (fun _ : Fin s => multiplier)
        (fun _ => 0) (fun row => row.val + 1) frequency =
          typeIPowerRowAmplitude c scale modulus Y multiplier frequency := by
    funext index
    exact typeIPowerRowAmplitude_eq_column c scale modulus Y multiplier frequency index
  have hactual := hrows scale modulus (fun _ : Fin s => multiplier)
    (fun _ => 0) (fun row => row.val + 1) sample H tau
    (fun row => by omega) (fun row => by have := row.isLt; omega)
    horiginal htau htauUpper hbox
  simpa only [Fintype.card_fin] using hactual (by
    intro frequency hfrequency
    obtain ⟨hfrequencyBox, hfrequencyNonzero⟩ := Finset.mem_filter.mp hfrequency
    have hfrequencyNat := (Transfer.mem_frequencyBox H frequency).mp hfrequencyBox
    have hcutoff (index : Fin s) : |(frequency index : ℝ)| ≤ Y ^ (v / 2) :=
      (show |(frequency index : ℝ)| ≤ (H : ℝ) by
        exact_mod_cast hfrequencyNat index).trans hH
    have hamp := hband X multiplier modulus rho tau frequency hscaleXY hmultiplier
      hellLow hellHigh hgapLow hgapHigh hmodulusLow hmodulusHigh
      hfrequencyNonzero hcutoff htau
    simpa only [hcolumns] using hamp)

end GelfondSarnak.PowerTransfer
