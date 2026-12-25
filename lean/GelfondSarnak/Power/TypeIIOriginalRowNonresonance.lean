import GelfondSarnak.Power.TypeIIRowAmplitudeBand
import GelfondSarnak.Power.OriginalRowBadBudget
import GelfondSarnak.Power.OriginalPairBudget
import GelfondSarnak.Transfer.PolynomialRows.Survivors

/-! # Original Type-II row tests outside the literal original bad pairs

The original integer pair is read as an actual two-group multiplier.
Its normalized values m*Y/X equal the original pair ratios m/M exactly.
The natural floor cutoff retains every integer pair-frequency with the
original real bound. The resulting actual amplitude band is inserted in
the original bad-center and row-budget theorem.

The finite family of bounded original orders is handled before Y is
chosen. No zero row is inserted and no replacement bad set is used.
The pair-density estimate remains the separate proved OriginalPairBudget
statement and is not assumed or reproved here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The actual two original signed integer multipliers, read in the real rows. -/
def originalPowerPairMultiplier (first second : ℤ) (group : Fin 2) : ℝ :=
  if group = 0 then (first : ℝ) else (second : ℝ)

/-- Paper: b:sp-powerscales, b:sp-sep. The actual normalized
multiplier is exactly its original pair-scale ratio when X=M*Y. -/
theorem normalizedPowerMultiplier_eq_original_ratio (multiplier : ℝ)
    {X Y pairScale : ℝ} (hY : 0 < Y) (hpairScale : 0 < pairScale)
    (hscale : X = pairScale * Y) :
    normalizedPowerMultiplier X Y multiplier = multiplier / pairScale := by
  unfold normalizedPowerMultiplier
  rw [hscale]
  field_simp [hY.ne', hpairScale.ne']
  <;> ring

/-- Paper: b:sp-powerscales, b:sp-sep. Outside the literal
original pair family, every actual real-cutoff integer pair test gives
the exact normalized-group separation. The cutoff is floored only after
using the proved integer absolute-value floor lemma. -/
theorem originalPowerPairFamily_normalized_tests (c : ℝ) (d : ℕ)
    {X Y pairScale cutoff : ℝ} (hY : 0 < Y) (hpairScale : 0 < pairScale)
    (hscale : X = pairScale * Y) (hcutoff : 0 ≤ cutoff)
    (eta : ℝ) (first second : Finset ℤ) (m1 m2 : ℤ)
    (hm1 : m1 ∈ first) (hm2 : m2 ∈ second)
    (hgood : (m1, m2) ∉ originalPowerPairFamilyBad c d pairScale ⌊cutoff⌋₊ eta first second)
    (h : Fin (d + 1)) (frequency : Fin 2 → ℤ) (hne : frequency ≠ 0)
    (hfrequency : ∀ group, |(frequency group : ℝ)| ≤ cutoff) :
    eta ≤ |∑ group : Fin 2, (frequency group : ℝ) *
      (normalizedPowerMultiplier X Y (originalPowerPairMultiplier m1 m2 group)) ^
        (c - (h.val : ℝ))| := by
  have hfloor (group : Fin 2) : |frequency group| ≤ (⌊cutoff⌋₊ : ℤ) :=
    Transfer.PolynomialRows.integer_abs_le_floor hcutoff (frequency group) (hfrequency group)
  have htest := originalPowerPairFamilyBad_tests c d pairScale ⌊cutoff⌋₊ eta first second
    m1 m2 hm1 hm2 hgood h frequency hne hfloor
  have hnormalized (m : ℝ) :=
    normalizedPowerMultiplier_eq_original_ratio m hY hpairScale hscale
  have hidentity : originalPowerPairPhase (c - (h.val : ℝ)) pairScale
      (frequency 0) (frequency 1) m1 m2 =
      ∑ group : Fin 2, (frequency group : ℝ) *
        (normalizedPowerMultiplier X Y (originalPowerPairMultiplier m1 m2 group)) ^
          (c - (h.val : ℝ)) := by
    simp [originalPowerPairPhase, Fin.sum_univ_two, originalPowerPairMultiplier, hnormalized]
  exact hidentity ▸ htest

private theorem bounded_originalPowerRowLabel_card {d s : ℕ}
    (choice : Fin (d + 1) → Fin (s + 1)) :
    Fintype.card (OriginalPowerRowLabel (Fin 2) (fun h => (choice h).val)) ≤
      2 * (d + 1) * s := by
  rw [originalPowerRowLabel_card, Fintype.card_fin]
  calc
    _ ≤ 2 * ∑ _h : Fin (d + 1), s :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun h _ => by have := (choice h).isLt; omega))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring

/-- Paper: b:sp-powerscales, b:sp-sep, b:sp-adm. Every actual
original pair outside its literal bad-pair family has the original
budgeted bad-center estimate and the genuine row tests outside those
same centers. The actual pair tests, coefficient-amplitude band and
counting bounds are all derived, rather than assumed. One threshold
precedes the original pair rectangle, dependent order family, multiplier
pair, modulus, sample and both frequency cutoffs. -/
theorem eventually_typeIIPowerRows_budgeted_nonresonance
    {c scale tau separation lowerGap modPower frequencyPower : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hscale : 0 < scale)
    (htau : 0 < tau) (hseparation : 0 < separation)
    (hdominance : tau / 10 + frequencyPower < separation)
    (hlowerBudget : lowerGap + tau / 10 + modPower < tau / 3)
    (hfrequencyPower : frequencyPower ≤ 1)
    (d s r : ℕ) (hs : 0 < s) (hsr : s ≤ r) (hr : 2 ≤ r)
    {F G zeta : ℝ} (hF : 0 ≤ F) (hzeta : 0 ≤ zeta)
    (htauUpper : tau < largeDerivativeKappa r / 100)
    (hmargin : zeta * ((((2 * (d + 1) * s : ℕ) : ℝ)) * F + 10 * G) <
      tau / (4 * (r : ℝ))) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (N X pairScale modulus rho : ℝ) (first second : Finset ℤ) (m1 m2 : ℤ)
        (order : Fin (d + 1) → ℕ) (sample : Finset ℤ) (H : ℕ),
      N = Y ^ zeta → (H : ℝ) ≤ N ^ F → (H : ℝ) ≤ Y ^ frequencyPower →
      X = Y ^ rho → X = pairScale * Y → 0 < pairScale →
      (∀ n ∈ first, (n : ℝ) ∈ Icc (pairScale / 4) (4 * pairScale)) →
      (∀ n ∈ second, (n : ℝ) ∈ Icc (pairScale / 4) (4 * pairScale)) →
      m1 ∈ first → m2 ∈ second →
      (m1, m2) ∉ originalPowerPairFamilyBad c d pairScale ⌊Y ^ frequencyPower⌋₊
        (Y ^ (-(tau / 10))) first second →
      (∀ h, order h ≤ s - h.val) →
      (∀ h, -lowerGap ≤ (c - (h.val : ℝ)) * rho - (order h : ℝ)) →
      c * rho ≤ (r : ℝ) - 3 → separation ≤ rho - 1 →
      1 ≤ modulus → modulus ≤ Y ^ modPower →
      Set.OrdConnected (sample : Set ℤ) →
      (∀ n ∈ sample, (n : ℝ) / Y ∈ Icc (1 : ℝ) 3) →
      (((originalPowerRowBadCenters c scale modulus
          (fun row : OriginalPowerRowLabel (Fin 2) order =>
            originalPowerPairMultiplier m1 m2 (originalPowerRowGroup row))
          originalPowerRowH originalPowerRowJ sample H (Y ^ (-tau))).card : ℝ) / Y ≤
        N ^ (-(10 * G))) ∧
      (∀ n ∈ sample,
        n ∉ originalPowerRowBadCenters c scale modulus
          (fun row : OriginalPowerRowLabel (Fin 2) order =>
            originalPowerPairMultiplier m1 m2 (originalPowerRowGroup row))
          originalPowerRowH originalPowerRowJ sample H (Y ^ (-tau)) →
        Transfer.RowNonresonance
          (fun row : OriginalPowerRowLabel (Fin 2) order =>
            originalPowerTaylorRow c scale modulus
              (originalPowerPairMultiplier m1 m2 (originalPowerRowGroup row))
              (originalPowerRowH row) (originalPowerRowJ row) n) (H : ℝ) (Y ^ (-tau))) := by
  have hmarginAt (choice : Fin (d + 1) → Fin (s + 1)) :
      zeta * ((Fintype.card (OriginalPowerRowLabel (Fin 2)
        (fun h => (choice h).val)) : ℝ) * F + 10 * G) < tau / (4 * (r : ℝ)) := by
    have hcard : (Fintype.card (OriginalPowerRowLabel (Fin 2)
        (fun h => (choice h).val)) : ℝ) ≤ ((2 * (d + 1) * s : ℕ) : ℝ) := by
      exact_mod_cast bounded_originalPowerRowLabel_card choice
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hcard hF) le_rfl) hzeta).trans_lt hmargin
  have hrows := fun choice : Fin (d + 1) → Fin (s + 1) =>
    eventually_originalPowerRows_budgeted_nonresonance_of_original_amplitude_band
      (κ := OriginalPowerRowLabel (Fin 2) (fun h => (choice h).val))
      hc s r hs hsr hr hF hzeta htau htauUpper (hmarginAt choice)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_all.mpr hrows,
    eventually_typeIIPowerAmplitude_band hc hscale htau hseparation hdominance
      hlowerBudget hfrequencyPower d s r hs hsr hr] with Y hY hrowsAt hbandAt
  intro N X pairScale modulus rho first second m1 m2 order sample H hN hH hHfrequency
    hscaleXY hpairScaleXY hpairScale hfirst hsecond hm1 hm2 hpairGood
    horder hresidual htop hgap hmodulusLow hmodulusHigh horiginal hsample
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hbox (group : Fin 2) : originalPowerPairMultiplier m1 m2 group ∈
      Icc (pairScale / 4) (4 * pairScale) := by
    fin_cases group
    · simpa [originalPowerPairMultiplier] using hfirst m1 hm1
    · simpa [originalPowerPairMultiplier] using hsecond m2 hm2
  have hmultiplier (group : Fin 2) : 0 < originalPowerPairMultiplier m1 m2 group :=
    lt_of_lt_of_le (div_pos hpairScale (by norm_num : (0 : ℝ) < 4)) (hbox group).1
  have hellLow (group : Fin 2) : (1 / 4 : ℝ) ≤
      normalizedPowerMultiplier X Y (originalPowerPairMultiplier m1 m2 group) := by
    rw [normalizedPowerMultiplier_eq_original_ratio _ hYpos hpairScale hpairScaleXY]
    apply (le_div_iff₀ hpairScale).mpr
    linarith [(hbox group).1]
  have hellHigh (group : Fin 2) :
      normalizedPowerMultiplier X Y (originalPowerPairMultiplier m1 m2 group) ≤ 4 := by
    rw [normalizedPowerMultiplier_eq_original_ratio _ hYpos hpairScale hpairScaleXY]
    exact (div_le_iff₀ hpairScale).mpr (hbox group).2
  have hpair := originalPowerPairFamily_normalized_tests c d hYpos hpairScale hpairScaleXY
    (Real.rpow_nonneg hYpos.le frequencyPower) (Y ^ (-(tau / 10)))
    first second m1 m2 hm1 hm2 hpairGood
  let choice : Fin (d + 1) → Fin (s + 1) := fun h =>
    ⟨order h, by have := horder h; omega⟩
  have hactual := hrowsAt choice N scale modulus
    (fun row : OriginalPowerRowLabel (Fin 2) order =>
      originalPowerPairMultiplier m1 m2 (originalPowerRowGroup row))
    originalPowerRowH originalPowerRowJ sample H hN hH
    (fun row => by have := (originalPowerRow_bounds row).2.1; omega)
    (fun row => originalPowerRow_column_bound order horder row) horiginal hsample
  apply hactual
  intro frequency hfrequency
  obtain ⟨hfrequencyBox, hfrequencyNonzero⟩ := Finset.mem_filter.mp hfrequency
  have hfrequencyInteger := (Transfer.mem_frequencyBox H frequency).mp hfrequencyBox
  have hcutoff (row : OriginalPowerRowLabel (Fin 2) order) :
      |(frequency row : ℝ)| ≤ Y ^ frequencyPower :=
    (show |(frequency row : ℝ)| ≤ (H : ℝ) by
      exact_mod_cast hfrequencyInteger row).trans hHfrequency
  exact hbandAt X modulus rho (originalPowerPairMultiplier m1 m2) order frequency
    hscaleXY hmultiplier hellLow hellHigh horder hresidual htop hgap
    hmodulusLow hmodulusHigh hfrequencyNonzero hcutoff hpair

end GelfondSarnak.PowerTransfer
