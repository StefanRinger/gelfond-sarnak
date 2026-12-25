import GelfondSarnak.Power.FinitePowerLargeAmplitude
import GelfondSarnak.Power.OriginalFiniteFourier
import GelfondSarnak.Power.OriginalIntegerCounts
import GelfondSarnak.Parameters.SelectionBudgets

/-! # The actual large-amplitude near-integer population

The Fourier cutoff is the literal floor of `Y^(4*kappa)`. Both frequency
signs use the original sum bound. The exact integer-to-finite-offset event
identity retains the mass `L/Y`; a closed original sample pays its genuine
last point separately. Every threshold precedes the amplitudes, sample,
radius and small exponent.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter Set
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.PowerTransfer

private theorem norm_original_intervalSum_neg_phase (A : ℤ) (L : ℕ) (phase : ℝ → ℝ) :
    ‖intervalSum A L (fun n => e (-phase (n : ℝ)))‖ =
      ‖intervalSum A L (fun n => e (phase (n : ℝ)))‖ := by
  simp only [intervalSum, e_neg, ← map_sum, RCLike.norm_conj]

/-- Paper: a:fejer, b:sp-analytic. The proved large-amplitude original sums control the actual
half-open integer population, with its literal rounded Fourier cutoff. The phase, sample and ambient
denominator are unchanged, including empty pieces. -/
theorem eventually_finitePower_large_Ico_count {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s r : ℕ)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : Fin s → ℝ) (W : ℝ)
      (A : ℤ) (L : ℕ) (radius : ℝ),
      Y ^ (1 / 2 : ℝ) < W → W ≤ Y ^ (r - 1) →
      (∀ index, |amplitude index| ≤ W) → (∃ index, |amplitude index| = W) →
      Y ≤ (A : ℝ) → (A : ℝ) + L ≤ 3 * Y → 0 ≤ radius →
      (((Finset.Ico A (A + (L : ℤ))).filter (fun n : ℤ =>
        circleNorm (scaledFinitePowerJet c amplitude Y 0 n) ≤ radius)).card : ℝ) / Y ≤
        4 * radius + (8 + finitePowerLargeAmplitudeConstant c s r) *
          Y ^ (-(2 * largeDerivativeKappa r)) := by
  have hk : 0 < largeDerivativeKappa r := by
    have h := (finitePower_large_saving_bounds hr).1
    linarith
  let C := finitePowerLargeAmplitudeConstant c s r
  have hC : 0 < C := finitePowerLargeAmplitudeConstant_pos c s r
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_floor_rpow_bounds (by positivity : 0 < 4 * largeDerivativeKappa r),
    eventually_finitePower_large_integer_fourier hc s r hs hsr hr] with Y hY hfloor hsum
  intro amplitude W A L radius hWlower hWupper hamplitude hmaximum hAlower hAright hradius
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  let H : ℕ := ⌊Y ^ (4 * largeDerivativeKappa r)⌋₊
  let E : ℝ := C * Y ^ (-(10 * largeDerivativeKappa r))
  have hE : 0 ≤ E := mul_nonneg hC.le (Real.rpow_nonneg hYpos.le _)
  have hfourier (frequency : ℤ) (hne : frequency ≠ 0) (hcut : |frequency| < (H : ℤ)) :
      ‖intervalSum A L (fun n =>
        e ((frequency : ℝ) * scaledFinitePowerJet c amplitude Y 0 (n : ℝ)))‖ ≤
        C * Y ^ (1 - 10 * largeDerivativeKappa r) := by
    have hfrequencyAbs : |(frequency : ℝ)| ≤ Y ^ (4 * largeDerivativeKappa r) := by
      have hcast : |(frequency : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hcut.le
      exact hcast.trans hfloor.2.2
    by_cases hpositive : 0 < frequency
    · exact hsum amplitude W frequency A L hWlower hWupper hamplitude hmaximum
        (by omega) ((le_abs_self _).trans hfrequencyAbs) hAlower hAright
    · have h := hsum amplitude W (-frequency) A L hWlower hWupper hamplitude hmaximum
        (by omega) (by simpa only [Int.cast_neg] using
          (neg_le_abs (frequency : ℝ)).trans hfrequencyAbs) hAlower hAright
      rw [← norm_original_intervalSum_neg_phase A L
        (fun t => (frequency : ℝ) * scaledFinitePowerJet c amplitude Y 0 t)]
      simpa only [Int.cast_neg, neg_mul] using h
  have hmode (frequency : ℤ) (hne : frequency ≠ 0) (hcut : |frequency| < (H : ℤ)) :
      ‖intervalSum A L (fun n =>
        e ((frequency : ℝ) * scaledFinitePowerJet c amplitude Y 0 (n : ℝ)))‖ ≤ Y * E := by
    apply (hfourier frequency hne hcut).trans_eq
    dsimp only [E]
    rw [show 1 - 10 * largeDerivativeKappa r =
      (1 : ℝ) + (-(10 * largeDerivativeKappa r)) by ring,
      Real.rpow_add hYpos, Real.rpow_one]
    ring
  have hcount := original_interval_small_circle_count A
    (scaledFinitePowerJet c amplitude Y 0) hYpos hfloor.1 hE hradius hmode
  have hevent := integer_original_event_count A L
    (fun n : ℤ => circleNorm (scaledFinitePowerJet c amplitude Y 0 n) ≤ radius)
  rw [← hevent] at hcount
  have hmass : (L : ℝ) / Y ≤ 2 := (div_le_iff₀ hYpos).mpr (by linarith)
  have hsqrt := Parameters.sqrt_floor_rpow_lower hYpos hfloor.2.1
  have hsqrtBound : 2 / Real.sqrt (H : ℝ) ≤
      4 * Y ^ (-(2 * largeDerivativeKappa r)) := by
    calc
      _ ≤ 2 / (Y ^ ((4 * largeDerivativeKappa r) / 2) / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
      _ = _ := by
        rw [show (4 * largeDerivativeKappa r) / 2 = 2 * largeDerivativeKappa r by ring,
          Real.rpow_neg hYpos.le]
        ring
  have hmodeBudget : (H : ℝ) * E ≤ C * Y ^ (-(2 * largeDerivativeKappa r)) := by
    calc
      _ ≤ Y ^ (4 * largeDerivativeKappa r) * (C * Y ^ (-(10 * largeDerivativeKappa r))) :=
        mul_le_mul_of_nonneg_right hfloor.2.2 hE
      _ = C * (Y ^ (4 * largeDerivativeKappa r) *
          Y ^ (-(10 * largeDerivativeKappa r))) := by ring
      _ = C * Y ^ (-(6 * largeDerivativeKappa r)) := by
        rw [← Real.rpow_add hYpos,
          show 4 * largeDerivativeKappa r + -(10 * largeDerivativeKappa r) =
            -(6 * largeDerivativeKappa r) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) hC.le
  apply hcount.trans
  calc
    _ ≤ 2 * (2 * radius + 4 * Y ^ (-(2 * largeDerivativeKappa r))) +
        C * Y ^ (-(2 * largeDerivativeKappa r)) :=
      add_le_add (mul_le_mul hmass (add_le_add le_rfl hsqrtBound)
        (by positivity) (by norm_num)) hmodeBudget
    _ = _ := by dsimp only [C]; ring

/-- Paper: a:fejer, b:sp-analytic. The same actual large-amplitude bound holds on an arbitrary
finite original integer interval. Its final center is counted explicitly, so the derivative domain
never extends to an unchecked successor of the maximum. -/
theorem eventually_finitePower_large_radius_count {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s r : ℕ)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : Fin s → ℝ) (sample : Finset ℤ)
      (W radius : ℝ),
      Set.OrdConnected (sample : Set ℤ) →
      Y ^ (1 / 2 : ℝ) < W → W ≤ Y ^ (r - 1) →
      (∀ index, |amplitude index| ≤ W) → (∃ index, |amplitude index| = W) →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) → 0 ≤ radius →
      ((sample.filter (fun n : ℤ =>
        circleNorm (scaledFinitePowerJet c amplitude Y 0 n) ≤ radius)).card : ℝ) / Y ≤
        4 * radius + (9 + finitePowerLargeAmplitudeConstant c s r) *
          Y ^ (-(2 * largeDerivativeKappa r)) := by
  have hmargin := finitePower_large_saving_bounds hr
  have hk : 0 < largeDerivativeKappa r := by linarith [hmargin.1]
  have hkUpper : 2 * largeDerivativeKappa r ≤ 1 := by linarith [hmargin.2.2]
  have hC := finitePowerLargeAmplitudeConstant_pos c s r
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_finitePower_large_Ico_count hc s r hs hsr hr] with Y hY hIco
  intro amplitude sample W radius horiginal hWlower hWupper hamplitude hmaximum hbox hradius
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  let event : ℤ → Prop :=
    fun n => circleNorm (scaledFinitePowerJet c amplitude Y 0 n) ≤ radius
  have hinverse : 1 / Y ≤ Y ^ (-(2 * largeDerivativeKappa r)) := by
    calc
      _ = Y ^ (-1 : ℝ) := by rw [Real.rpow_neg hYpos.le, Real.rpow_one, one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  by_cases hnonempty : sample.Nonempty
  · let first := sample.min' hnonempty
    let last := sample.max' hnonempty
    have horder : first ≤ last := Finset.min'_le sample _ (Finset.max'_mem sample hnonempty)
    have hsample : sample = Finset.Icc first last :=
      int_finset_eq_Icc_extrema sample horiginal hnonempty
    have hfirst := hbox first (Finset.min'_mem sample hnonempty)
    have hlast := hbox last (Finset.max'_mem sample hnonempty)
    have hfirstY : Y ≤ (first : ℝ) := by
      simpa only [one_mul] using (le_div_iff₀ hYpos).mp hfirst.1
    have hlastY : (last : ℝ) ≤ 3 * Y := (div_le_iff₀ hYpos).mp hlast.2
    have hcount := hIco amplitude W first (last - first).toNat radius
      hWlower hWupper hamplitude hmaximum hfirstY
      (by simpa only [integer_span_toNat_real_end first last horder] using hlastY) hradius
    have hpart : (((Finset.Ico first last).filter event).card : ℝ) / Y ≤
        4 * radius + (8 + finitePowerLargeAmplitudeConstant c s r) *
          Y ^ (-(2 * largeDerivativeKappa r)) := by
      simpa only [integer_span_toNat_end first last horder] using hcount
    have hendpoint : (((Finset.Icc first last).filter event).card : ℝ) ≤
        (((Finset.Ico first last).filter event).card : ℝ) + 1 := by
      exact_mod_cast integer_Icc_event_count_le_Ico_add_one first last event
    change ((sample.filter event).card : ℝ) / Y ≤ _
    rw [hsample]
    calc
      _ ≤ ((((Finset.Ico first last).filter event).card : ℝ) + 1) / Y :=
        div_le_div_of_nonneg_right hendpoint hYpos.le
      _ = (((Finset.Ico first last).filter event).card : ℝ) / Y + 1 / Y := add_div _ _ _
      _ ≤ 4 * radius + (8 + finitePowerLargeAmplitudeConstant c s r) *
          Y ^ (-(2 * largeDerivativeKappa r)) + Y ^ (-(2 * largeDerivativeKappa r)) :=
        add_le_add hpart hinverse
      _ = _ := by ring
  · have hempty : sample = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    rw [hempty]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- The fixed final constant for the true large-amplitude near-integer count. -/
def finitePowerLargeCountConstant (c : ℝ) (s r : ℕ) : ℝ :=
  finitePowerLargeAmplitudeConstant c s r + 13

/-- Paper: b:sp-analytic. The large
counting constant is positive before all coefficients, samples and exponents. -/
theorem finitePowerLargeCountConstant_pos (c : ℝ) (s r : ℕ) :
    0 < finitePowerLargeCountConstant c s r := by
  have h := finitePowerLargeAmplitudeConstant_pos c s r
  unfold finitePowerLargeCountConstant
  linarith

/-- Paper: b:sp-analytic. The paper's
small-exponent range fits simultaneously below the radius exponent and
the actual Fourier error exponent, without a tau-dependent threshold. -/
theorem finitePower_counting_tau_bounds {r : ℕ} (hr : 2 ≤ r) {tau : ℝ}
    (htau : 0 < tau) (htauUpper : tau < largeDerivativeKappa r / 100) :
    tau ≤ 1 ∧ tau / (4 * (r : ℝ)) ≤ tau ∧
      tau / (4 * (r : ℝ)) ≤ 2 * largeDerivativeKappa r := by
  have hmargin := finitePower_large_saving_bounds hr
  have hk : 0 < largeDerivativeKappa r := by linarith [hmargin.1]
  have hrReal : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hdenominator : 0 < 4 * (r : ℝ) := by positivity
  have hratio : tau / (4 * (r : ℝ)) ≤ tau := by
    apply (div_le_iff₀ hdenominator).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ 4 * (r : ℝ) by linarith) htau.le
  exact ⟨by linarith [hmargin.2.2], hratio, hratio.trans (by linarith)⟩

/-- Paper: a:fejer, b:sp-analytic. The actual large-amplitude phase has the paper's near-integer
saving for every original finite integer interval. The common threshold is chosen before tau as well
as before all coefficients, amplitudes and samples. -/
theorem eventually_finitePower_large_amplitude_near_integer_count {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s r : ℕ)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (amplitude : Fin s → ℝ) (sample : Finset ℤ) (W tau : ℝ),
      Set.OrdConnected (sample : Set ℤ) →
      0 < tau → tau < largeDerivativeKappa r / 100 →
      Y ^ (1 / 2 : ℝ) < W → W ≤ Y ^ (r - 1) →
      (∀ index, |amplitude index| ≤ W) → (∃ index, |amplitude index| = W) →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) →
      ((sample.filter (fun n : ℤ =>
        circleNorm (scaledFinitePowerJet c amplitude Y 0 n) ≤ Y ^ (-tau))).card : ℝ) / Y ≤
        finitePowerLargeCountConstant c s r * Y ^ (-(tau / (4 * (r : ℝ)))) := by
  have hC := finitePowerLargeAmplitudeConstant_pos c s r
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_finitePower_large_radius_count hc s r hs hsr hr] with Y hY hcount
  intro amplitude sample W tau horiginal htau htauUpper hWlower hWupper hamplitude hmaximum hbox
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hfit := finitePower_counting_tau_bounds hr htau htauUpper
  have hradius : Y ^ (-tau) ≤ Y ^ (-(tau / (4 * (r : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le hY (neg_le_neg hfit.2.1)
  have herror : Y ^ (-(2 * largeDerivativeKappa r)) ≤ Y ^ (-(tau / (4 * (r : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le hY (neg_le_neg hfit.2.2)
  have h := hcount amplitude sample W (Y ^ (-tau)) horiginal hWlower hWupper
    hamplitude hmaximum hbox (Real.rpow_nonneg hYpos.le _)
  apply h.trans
  calc
    _ ≤ 4 * Y ^ (-(tau / (4 * (r : ℝ)))) +
        (9 + finitePowerLargeAmplitudeConstant c s r) * Y ^ (-(tau / (4 * (r : ℝ)))) :=
      add_le_add (mul_le_mul_of_nonneg_left hradius (by norm_num))
        (mul_le_mul_of_nonneg_left herror (by positivity))
    _ = _ := by unfold finitePowerLargeCountConstant; ring

end GelfondSarnak.PowerTransfer
