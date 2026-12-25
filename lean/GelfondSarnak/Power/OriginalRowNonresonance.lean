import GelfondSarnak.Power.OriginalRowCombination
import GelfondSarnak.Power.FinitePowerCounting
import GelfondSarnak.Transfer.PolynomialRows.StoppingTests
import GelfondSarnak.Transfer.RowWeyl

/-! # Original power-row tests from their actual coefficient amplitude band

The exceptional centers are the literal near-integer events for the
original Taylor rows and the original finite nonzero frequency box.
Their actual column coefficients are grouped by the proved exact row
identity. The remaining hypothesis is the explicit amplitude band of
those coefficients, not a counting or row-nonresonance assertion.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The actual near-integer centers for one original Taylor-row test. -/
def originalPowerRowNearCenters {κ : Type*} [Fintype κ]
    (c scale modulus : ℝ) (multiplier : κ → ℝ) (h j : κ → ℕ)
    (frequency : κ → ℤ) (sample : Finset ℤ) (gap : ℝ) : Finset ℤ :=
  sample.filter (fun n => circleNorm (∑ row : κ, (frequency row : ℝ) *
    originalPowerTaylorRow c scale modulus (multiplier row) (h row) (j row) n) ≤ gap)

/-- The literal original bad-center event over the actual nonzero test box. -/
def originalPowerRowBadCenters {κ : Type*} [Fintype κ]
    (c scale modulus : ℝ) (multiplier : κ → ℝ) (h j : κ → ℕ)
    (sample : Finset ℤ) (H : ℕ) (gap : ℝ) : Finset ℤ :=
  sample.filter (fun n => ∃ frequency ∈
    (Transfer.frequencyBox κ H).filter (fun f : κ → ℤ => f ≠ 0),
    circleNorm (∑ row : κ, (frequency row : ℝ) *
      originalPowerTaylorRow c scale modulus (multiplier row) (h row) (j row) n) ≤ gap)

/-- Paper: b:sp-rows, b:sp-adm. The original bad centers belong to the actual supplied
sample. -/
theorem originalPowerRowBadCenters_subset {κ : Type*} [Fintype κ]
    (c scale modulus : ℝ) (multiplier : κ → ℝ) (h j : κ → ℕ)
    (sample : Finset ℤ) (H : ℕ) (gap : ℝ) :
    originalPowerRowBadCenters c scale modulus multiplier h j sample H gap ⊆ sample := by
  intro n hn
  exact (Finset.mem_filter.mp hn).1

/-- Paper: b:sp-rows, b:sp-adm. The existential original event is exactly the finite union of its
genuine individual tests, with every original frequency and endpoint retained. -/
theorem originalPowerRowBadCenters_eq_biUnion {κ : Type*} [Fintype κ]
    (c scale modulus : ℝ) (multiplier : κ → ℝ) (h j : κ → ℕ)
    (sample : Finset ℤ) (H : ℕ) (gap : ℝ) :
    originalPowerRowBadCenters c scale modulus multiplier h j sample H gap =
      ((Transfer.frequencyBox κ H).filter (fun f : κ → ℤ => f ≠ 0)).biUnion
        (fun frequency => originalPowerRowNearCenters c scale modulus multiplier h j
          frequency sample gap) := by
  ext n
  simp only [originalPowerRowBadCenters, originalPowerRowNearCenters,
    Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hn, frequency, hfrequency, hnear⟩
    exact ⟨frequency, hfrequency, hn, hnear⟩
  · rintro ⟨frequency, hfrequency, hn, hnear⟩
    exact ⟨hn, frequency, hfrequency, hnear⟩

/-- Paper: b:sp-rows, b:sp-adm. Every original center outside the literal bad event satisfies the
`RowNonresonance` definition for the exact original row values and cutoff. -/
theorem originalPowerRowBadCenters_nonresonance {κ : Type*} [Fintype κ]
    (c scale modulus : ℝ) (multiplier : κ → ℝ) (h j : κ → ℕ)
    (sample : Finset ℤ) (H : ℕ) (gap : ℝ) (n : ℤ) (hn : n ∈ sample)
    (hgood : n ∉ originalPowerRowBadCenters c scale modulus multiplier h j sample H gap) :
    Transfer.RowNonresonance
      (fun row : κ => originalPowerTaylorRow c scale modulus (multiplier row)
        (h row) (j row) n) (H : ℝ) gap := by
  intro frequency hne hfrequency
  by_contra hseparation
  apply hgood
  refine Finset.mem_filter.mpr ⟨hn, frequency, ?_, (lt_of_not_ge hseparation).le⟩
  refine Finset.mem_filter.mpr ⟨(Transfer.mem_frequencyBox H frequency).mpr ?_, hne⟩
  intro row
  exact_mod_cast hfrequency row

/-- Paper: b:sp-count, b:sp-rows, b:sp-analytic, b:sp-powerscales.
The actual near-integer event of one original Taylor-row combination is
exactly the event of its proved column-amplitude power phase. No counting
estimate or replacement phase is used in this identity. -/
theorem originalPowerRowNearCenters_eq_column_phase {κ : Type*} [Fintype κ]
    (r : ℕ) (c scale modulus : ℝ) (multiplier : κ → ℝ) (h j : κ → ℕ)
    (frequency : κ → ℤ) (sample : Finset ℤ) (gap : ℝ)
    (hlower : ∀ row, 1 ≤ h row + j row) (hupper : ∀ row, h row + j row ≤ r)
    {Y : ℝ} (hY : 0 < Y)
    (hbox : ∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) :
    originalPowerRowNearCenters c scale modulus multiplier h j frequency sample gap =
      sample.filter (fun n : ℤ => circleNorm (scaledFinitePowerJet c
        (originalPowerColumnAmplitude r c scale modulus Y multiplier h j frequency) Y 0 n) ≤ gap) := by
  unfold originalPowerRowNearCenters
  apply Finset.filter_congr
  intro n hn
  have hnY : Y ≤ (n : ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ hY).mp (hbox n hn).1
  rw [originalPowerRows_integer_eq_scaledFinitePowerJet r c scale modulus multiplier
    h j frequency hlower hupper hY n hnY]

/-- Paper: b:sp-count, b:sp-rows, b:sp-adm, b:sp-analytic, b:sp-adm.
The proved actual finite-power count gives the original bad-center union
bound and the genuine row tests outside it, provided the explicit actual
column amplitudes satisfy their stated band. This coefficient-dominance
condition is the remaining input. The actual column count and the larger analytic order
are independent parameters, so no zero columns are inserted. The threshold
precedes the original rows, cutoff, sample and small exponent. -/
theorem eventually_originalPowerRows_nonresonance_of_original_amplitude_band_with_order
    {κ : Type*} [Fintype κ] {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s r : ℕ)
    (hs : 0 < s) (hsr : s ≤ r) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (scale modulus : ℝ) (multiplier : κ → ℝ)
      (h j : κ → ℕ) (sample : Finset ℤ) (H : ℕ) (tau : ℝ),
      (∀ row, 1 ≤ h row + j row) → (∀ row, h row + j row ≤ s) →
      Set.OrdConnected (sample : Set ℤ) →
      0 < tau → tau < largeDerivativeKappa r / 100 →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) →
      (∀ frequency ∈ (Transfer.frequencyBox κ H).filter (fun f : κ → ℤ => f ≠ 0),
        Y ^ (-(tau / 3)) ≤ finitePowerAmplitude hs
          (originalPowerColumnAmplitude s c scale modulus Y multiplier h j frequency) ∧
        finitePowerAmplitude hs
          (originalPowerColumnAmplitude s c scale modulus Y multiplier h j frequency) ≤ Y ^ (r - 1)) →
      (((originalPowerRowBadCenters c scale modulus multiplier h j sample H
          (Y ^ (-tau))).card : ℝ) / Y ≤
          (((2 * H + 1) ^ Fintype.card κ : ℕ) : ℝ) * finitePowerCountConstant c s r *
            Y ^ (-(tau / (4 * (r : ℝ))))) ∧
      (∀ n ∈ sample,
        n ∉ originalPowerRowBadCenters c scale modulus multiplier h j sample H (Y ^ (-tau)) →
        Transfer.RowNonresonance
          (fun row : κ => originalPowerTaylorRow c scale modulus (multiplier row)
            (h row) (j row) n) (H : ℝ) (Y ^ (-tau))) := by
  have hC := finitePowerCountConstant_pos c s r
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_finitePower_near_integer_count_actual_maximum hc s r hs hsr hr]
      with Y hY hcount
  intro scale modulus multiplier h j sample H tau hlower hupper horiginal htau htauUpper hbox hband
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  let frequencies := (Transfer.frequencyBox κ H).filter (fun f : κ → ℤ => f ≠ 0)
  let near := fun frequency : κ → ℤ =>
    originalPowerRowNearCenters c scale modulus multiplier h j frequency sample (Y ^ (-tau))
  have hone (frequency : κ → ℤ) (hfrequency : frequency ∈ frequencies) :
      ((near frequency).card : ℝ) / Y ≤
        finitePowerCountConstant c s r * Y ^ (-(tau / (4 * (r : ℝ)))) := by
    have hband' := hband frequency hfrequency
    have hactual := hcount
      (originalPowerColumnAmplitude s c scale modulus Y multiplier h j frequency)
      sample tau horiginal htau htauUpper hband'.1 hband'.2 hbox
    change ((originalPowerRowNearCenters c scale modulus multiplier h j frequency
      sample (Y ^ (-tau))).card : ℝ) / Y ≤ _
    rw [originalPowerRowNearCenters_eq_column_phase s c scale modulus multiplier h j
      frequency sample (Y ^ (-tau)) hlower hupper hYpos hbox]
    exact hactual
  have hfrequencyCount : frequencies.card ≤ (2 * H + 1) ^ Fintype.card κ :=
    (Finset.card_filter_le _ _).trans_eq (Transfer.PolynomialRows.frequencyBox_card κ H)
  have hbadCard :
      (originalPowerRowBadCenters c scale modulus multiplier h j sample H (Y ^ (-tau))).card ≤
        ∑ frequency ∈ frequencies, (near frequency).card := by
    rw [originalPowerRowBadCenters_eq_biUnion]
    exact Finset.card_biUnion_le
  have hbadReal :
      ((originalPowerRowBadCenters c scale modulus multiplier h j sample H
          (Y ^ (-tau))).card : ℝ) ≤
        ∑ frequency ∈ frequencies, ((near frequency).card : ℝ) := by
    exact_mod_cast hbadCard
  constructor
  · calc
      _ ≤ (∑ frequency ∈ frequencies, ((near frequency).card : ℝ)) / Y :=
        div_le_div_of_nonneg_right hbadReal hYpos.le
      _ = ∑ frequency ∈ frequencies, ((near frequency).card : ℝ) / Y :=
        by rw [Finset.sum_div]
      _ ≤ ∑ _frequency ∈ frequencies,
          finitePowerCountConstant c s r * Y ^ (-(tau / (4 * (r : ℝ)))) :=
        Finset.sum_le_sum (fun frequency hfrequency => hone frequency hfrequency)
      _ = (frequencies.card : ℝ) *
          (finitePowerCountConstant c s r * Y ^ (-(tau / (4 * (r : ℝ))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * H + 1) ^ Fintype.card κ : ℕ) : ℝ) *
          (finitePowerCountConstant c s r * Y ^ (-(tau / (4 * (r : ℝ))))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hfrequencyCount)
          (mul_nonneg hC.le (Real.rpow_nonneg hYpos.le _))
      _ = _ := by ring
  · intro n hn hgood
    exact originalPowerRowBadCenters_nonresonance c scale modulus multiplier h j
      sample H (Y ^ (-tau)) n hn hgood

/-- Paper: b:sp-count, b:sp-rows, b:sp-adm, b:sp-analytic, b:sp-adm.
The proved actual finite-power count gives the original bad-center union
bound and the genuine row tests outside it, provided the explicit actual
column amplitudes satisfy their stated band. This coefficient-dominance
condition is the remaining input. The threshold precedes the original rows, cutoff, sample
and small exponent. -/
theorem eventually_originalPowerRows_nonresonance_of_original_amplitude_band
    {κ : Type*} [Fintype κ] {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (r : ℕ) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (scale modulus : ℝ) (multiplier : κ → ℝ)
      (h j : κ → ℕ) (sample : Finset ℤ) (H : ℕ) (tau : ℝ),
      (∀ row, 1 ≤ h row + j row) → (∀ row, h row + j row ≤ r) →
      Set.OrdConnected (sample : Set ℤ) →
      0 < tau → tau < largeDerivativeKappa r / 100 →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) →
      (∀ frequency ∈ (Transfer.frequencyBox κ H).filter (fun f : κ → ℤ => f ≠ 0),
        Y ^ (-(tau / 3)) ≤ finitePowerAmplitude (by omega : 0 < r)
          (originalPowerColumnAmplitude r c scale modulus Y multiplier h j frequency) ∧
        finitePowerAmplitude (by omega : 0 < r)
          (originalPowerColumnAmplitude r c scale modulus Y multiplier h j frequency) ≤ Y ^ (r - 1)) →
      (((originalPowerRowBadCenters c scale modulus multiplier h j sample H
          (Y ^ (-tau))).card : ℝ) / Y ≤
          (((2 * H + 1) ^ Fintype.card κ : ℕ) : ℝ) * finitePowerCountConstant c r r *
            Y ^ (-(tau / (4 * (r : ℝ))))) ∧
      (∀ n ∈ sample,
        n ∉ originalPowerRowBadCenters c scale modulus multiplier h j sample H (Y ^ (-tau)) →
        Transfer.RowNonresonance
          (fun row : κ => originalPowerTaylorRow c scale modulus (multiplier row)
            (h row) (j row) n) (H : ℝ) (Y ^ (-tau))) := by
  exact eventually_originalPowerRows_nonresonance_of_original_amplitude_band_with_order
    hc r r (by omega) le_rfl hr

end GelfondSarnak.PowerTransfer
