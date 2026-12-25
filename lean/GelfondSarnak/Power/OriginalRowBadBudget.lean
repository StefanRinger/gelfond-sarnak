import GelfondSarnak.Parameters.PowerBudgets
import GelfondSarnak.Power.OriginalRowNonresonance

/-! # The original finite frequency-box cost in the common local scale

The fixed factor 3^B and the actual finite-power counting constant are
absorbed using the strict-power budget. The scale equality is
literal, and the threshold precedes the frequency cutoff and all actual
row data. The concrete corollary keeps the original bad set and the
explicit original coefficient-amplitude band.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-small, b:sp-adm. The genuine box cost is absorbed by the strict common-scale margin.
The visible fixed constant is `3^B*C`; neither the cutoff nor the actual scale parameter is chosen
before the shared threshold. This is a purely numerical comparison, with no exceptional-set or
row-test hypothesis. -/
theorem eventually_original_frequency_box_budget (B : ℕ)
    {C F G zeta decay : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) (hzeta : 0 ≤ zeta)
    (hmargin : zeta * ((B : ℝ) * F + 10 * G) < decay) :
    ∀ᶠ Y : ℝ in atTop, ∀ (N : ℝ) (H : ℕ), N = Y ^ zeta →
      (H : ℝ) ≤ N ^ F →
      (((2 * H + 1) ^ B : ℕ) : ℝ) * C * Y ^ (-decay) ≤ N ^ (-(10 * G)) := by
  have hexponent : zeta * (B : ℝ) * F - decay < zeta * (-(10 * G)) := by
    nlinarith [hmargin]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_const_mul_rpow_le ((3 : ℝ) ^ B * C) hexponent]
      with Y hY hbudget
  intro N H hscale hH
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hcutoff : (H : ℝ) ≤ Y ^ (zeta * F) := by
    simpa only [hscale, ← Real.rpow_mul hYpos.le] using hH
  have hpowerOne : 1 ≤ Y ^ (zeta * F) :=
    Real.one_le_rpow hY (mul_nonneg hzeta hF)
  have hboxBase : 2 * (H : ℝ) + 1 ≤ 3 * Y ^ (zeta * F) := by linarith
  have hbox : (((2 * H + 1) ^ B : ℕ) : ℝ) ≤
      (3 : ℝ) ^ B * Y ^ (zeta * (B : ℝ) * F) := by
    calc
      _ = (2 * (H : ℝ) + 1) ^ B := by push_cast; rfl
      _ ≤ (3 * Y ^ (zeta * F)) ^ B :=
        pow_le_pow_left₀ (by positivity) hboxBase B
      _ = (3 : ℝ) ^ B * Y ^ (zeta * (B : ℝ) * F) := by
        rw [mul_pow, Parameters.rpow_nat_power hYpos.le]
        congr 1
        congr 1
        ring
  calc
    _ ≤ ((3 : ℝ) ^ B * Y ^ (zeta * (B : ℝ) * F)) * C * Y ^ (-decay) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbox hC)
        (Real.rpow_nonneg hYpos.le _)
    _ = ((3 : ℝ) ^ B * C) * Y ^ (zeta * (B : ℝ) * F - decay) := by
      calc
        _ = ((3 : ℝ) ^ B * C) *
            (Y ^ (zeta * (B : ℝ) * F) * Y ^ (-decay)) := by ring
        _ = _ := by rw [← Real.rpow_add hYpos, sub_eq_add_neg]
    _ ≤ Y ^ (zeta * (-(10 * G))) := hbudget
    _ = N ^ (-(10 * G)) := by rw [hscale, ← Real.rpow_mul hYpos.le]

/-- Paper: b:sp-rows, b:sp-adm, b:sp-powerscales, b:sp-adm.
The proved actual original-row count has the common local bad-mass budget
under the explicit true coefficient-amplitude band and the fixed strict
scale margin. The same original bad centers and original row values are
retained. -/
theorem eventually_originalPowerRows_budgeted_nonresonance_of_original_amplitude_band
    {κ : Type*} [Fintype κ] {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s r : ℕ)
    (hs : 0 < s) (hsr : s ≤ r) (hr : 2 ≤ r)
    {F G zeta tau : ℝ} (hF : 0 ≤ F) (hzeta : 0 ≤ zeta)
    (htau : 0 < tau) (htauUpper : tau < largeDerivativeKappa r / 100)
    (hmargin : zeta * ((Fintype.card κ : ℝ) * F + 10 * G) < tau / (4 * (r : ℝ))) :
    ∀ᶠ Y : ℝ in atTop, ∀ (N scale modulus : ℝ) (multiplier : κ → ℝ)
      (h j : κ → ℕ) (sample : Finset ℤ) (H : ℕ),
      N = Y ^ zeta → (H : ℝ) ≤ N ^ F →
      (∀ row, 1 ≤ h row + j row) → (∀ row, h row + j row ≤ s) →
      Set.OrdConnected (sample : Set ℤ) →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) →
      (∀ frequency ∈ (Transfer.frequencyBox κ H).filter (fun f : κ → ℤ => f ≠ 0),
        Y ^ (-(tau / 3)) ≤ finitePowerAmplitude hs
          (originalPowerColumnAmplitude s c scale modulus Y multiplier h j frequency) ∧
        finitePowerAmplitude hs
          (originalPowerColumnAmplitude s c scale modulus Y multiplier h j frequency) ≤
            Y ^ (r - 1)) →
      (((originalPowerRowBadCenters c scale modulus multiplier h j sample H
          (Y ^ (-tau))).card : ℝ) / Y ≤ N ^ (-(10 * G))) ∧
      (∀ n ∈ sample,
        n ∉ originalPowerRowBadCenters c scale modulus multiplier h j sample H (Y ^ (-tau)) →
        Transfer.RowNonresonance
          (fun row : κ => originalPowerTaylorRow c scale modulus (multiplier row)
            (h row) (j row) n) (H : ℝ) (Y ^ (-tau))) := by
  filter_upwards [
    eventually_originalPowerRows_nonresonance_of_original_amplitude_band_with_order
      (κ := κ) hc s r hs hsr hr,
    eventually_original_frequency_box_budget (Fintype.card κ)
      (finitePowerCountConstant_pos c s r).le hF hzeta hmargin]
      with Y hrows hbudget
  intro N scale modulus multiplier h j sample H hscale hcutoff hlower hupper
    horiginal hbox hband
  have hactual := hrows scale modulus multiplier h j sample H tau
    hlower hupper horiginal htau htauUpper hbox hband
  exact ⟨hactual.1.trans (hbudget N H hscale hcutoff), hactual.2⟩

end GelfondSarnak.PowerTransfer
