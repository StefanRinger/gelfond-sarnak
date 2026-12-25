import GelfondSarnak.Power.OriginalGroupedCoefficientBounds
import GelfondSarnak.Power.AmplitudeMaximum

/-! # The actual Type-II power-row amplitude band

The original nonzero row frequency selects a genuine occupied column.
Its actual first occupied height dominates after the original pair test
is inserted. The original scale/modulus factor is then restored before
fixed constants are absorbed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-powerscales, b:sp-adm. The genuine Type-II column
maximum satisfies the original analytic amplitude band. Its lower bound
comes from the actual least occupied height and the original two-group
separation test; its upper bound comes from the actual frequency cutoff.
The original modulus, multipliers, dependent row family and scale ratio
are supplied only after the common threshold has been chosen. -/
theorem eventually_typeIIPowerAmplitude_band
    {c scale tau separation lowerGap modPower frequencyPower : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hscale : 0 < scale)
    (htau : 0 < tau) (hseparation : 0 < separation)
    (hdominance : tau / 10 + frequencyPower < separation)
    (hlowerBudget : lowerGap + tau / 10 + modPower < tau / 3)
    (hfrequencyPower : frequencyPower ≤ 1)
    (d s r : ℕ) (hs : 0 < s) (hsr : s ≤ r) (hr : 2 ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X modulus rho : ℝ) (multiplier : Fin 2 → ℝ)
      (order : Fin (d + 1) → ℕ)
      (frequency : OriginalPowerRowLabel (Fin 2) order → ℤ),
      X = Y ^ rho → (∀ group, 0 < multiplier group) →
      (∀ group, (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y (multiplier group)) →
      (∀ group, normalizedPowerMultiplier X Y (multiplier group) ≤ 4) →
      (∀ h, order h ≤ s - h.val) →
      (∀ h, -lowerGap ≤ (c - (h.val : ℝ)) * rho - (order h : ℝ)) →
      c * rho ≤ (r : ℝ) - 3 → separation ≤ rho - 1 →
      1 ≤ modulus → modulus ≤ Y ^ modPower →
      frequency ≠ 0 → (∀ row, |(frequency row : ℝ)| ≤ Y ^ frequencyPower) →
      (∀ (h : Fin (d + 1)) (pairFrequency : Fin 2 → ℤ),
        pairFrequency ≠ 0 → (∀ group, |(pairFrequency group : ℝ)| ≤ Y ^ frequencyPower) →
        Y ^ (-(tau / 10)) ≤ |∑ group : Fin 2, (pairFrequency group : ℝ) *
          (normalizedPowerMultiplier X Y (multiplier group)) ^ (c - (h.val : ℝ))|) →
      Y ^ (-(tau / 3)) ≤ finitePowerAmplitude hs
        (originalPowerColumnAmplitude s c scale modulus Y
          (fun row : OriginalPowerRowLabel (Fin 2) order => multiplier (originalPowerRowGroup row))
          originalPowerRowH originalPowerRowJ frequency) ∧
      finitePowerAmplitude hs
        (originalPowerColumnAmplitude s c scale modulus Y
          (fun row : OriginalPowerRowLabel (Fin 2) order => multiplier (originalPowerRowGroup row))
          originalPowerRowH originalPowerRowJ frequency) ≤ Y ^ (r - 1) := by
  let lower := originalColumnBinomialLower c d s
  let upper := originalGroupedCoefficientUpper (Fin 2) c d s
  let lowerConstant := scale * (lower / 2)
  let upperConstant := scale * ((d + 1 : ℕ) : ℝ) * upper
  have hlower : 0 < lower := originalColumnBinomialLower_pos hc d s
  have hupper : 0 < upper := originalGroupedCoefficientUpper_pos (Fin 2) c d s
  have hlowerConstant : 0 < lowerConstant := mul_pos hscale (by positivity)
  have hupperConstant : 0 ≤ upperConstant := by dsimp only [upperConstant]; positivity
  have hlowerExponent : -(tau / 3) < -lowerGap - tau / 10 - modPower := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_separatedPowerColumn_lower d hlower hupper.le hseparation hdominance,
    Parameters.eventually_rpow_le_const_mul_rpow hlowerConstant hlowerExponent,
    Parameters.eventually_const_mul_rpow_le upperConstant
      (show (r : ℝ) - 3 < (r : ℝ) - 1 by linarith)] with
      Y hY hdominanceAt hlowerAt hupperAt
  intro X modulus rho multiplier order frequency hscaleXY hmultiplier hellLow hellHigh
    horder hresidual htop hgap hmodulusLow hmodulusHigh hfrequency hcutoff hpair
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hmodulus : 0 < modulus := zero_lt_one.trans_le hmodulusLow
  have hgapNonneg : 0 ≤ rho - 1 := hseparation.le.trans hgap
  let ell := fun group : Fin 2 => normalizedPowerMultiplier X Y (multiplier group)
  let amplitude := originalPowerColumnAmplitude s c scale modulus Y
    (fun row : OriginalPowerRowLabel (Fin 2) order => multiplier (originalPowerRowGroup row))
    originalPowerRowH originalPowerRowJ frequency
  have hidentity (column : Fin s) : amplitude column =
      (scale / modulus) * separatedPowerColumn
        (originalPowerGroupedCoefficient order c ell frequency column)
        Y (c * rho - ((column.val + 1 : ℕ) : ℝ)) (rho - 1) :=
    originalPowerColumnAmplitude_eq_grouped order c scale modulus multiplier frequency
      hYpos hmultiplier hscaleXY column
  have hcoefficient (column : Fin s) (h : Fin (d + 1)) :
      |originalPowerGroupedCoefficient order c ell frequency column h| ≤ upper * Y ^ frequencyPower :=
    originalPowerGroupedCoefficient_abs_le order c ell frequency
      (Real.rpow_nonneg hYpos.le _) hcutoff hellLow hellHigh column h
  change Y ^ (-(tau / 3)) ≤ finitePowerAmplitude hs amplitude ∧
    finitePowerAmplitude hs amplitude ≤ Y ^ (r - 1)
  constructor
  · obtain ⟨column, first, hoccupied, hvanish, hvalid⟩ :=
      exists_originalPowerColumn_first order horder frequency hfrequency
    have hpairNonzero :
        (fun group : Fin 2 => originalPowerColumnFrequency order frequency column first group) ≠ 0 := by
      intro hzero
      obtain ⟨group, hgroup⟩ := hoccupied
      exact hgroup (congrFun hzero group)
    have hpairCutoff (group : Fin 2) :
        |(originalPowerColumnFrequency order frequency column first group : ℝ)| ≤ Y ^ frequencyPower :=
      originalPowerColumnFrequency_abs_le order frequency
        (Real.rpow_nonneg hYpos.le _) hcutoff column first group
    have hleading := originalPowerGroupedCoefficient_lower order c ell frequency column first
      (Real.rpow_nonneg hYpos.le (-(tau / 10)))
      (hpair first (fun group => originalPowerColumnFrequency order frequency column first group)
        hpairNonzero hpairCutoff)
    have hbefore (h : Fin (d + 1)) (hh : h < first) :
        originalPowerGroupedCoefficient order c ell frequency column h = 0 := by
      simp only [originalPowerGroupedCoefficient, hvanish h hh, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, mul_zero]
    have hdominant := hdominanceAt
      (originalPowerGroupedCoefficient order c ell frequency column) first
      (c * rho - ((column.val + 1 : ℕ) : ℝ)) (rho - 1)
      hgap hbefore hleading (hcoefficient column)
    have hcolumnNat : column.val + 1 ≤ first.val + order first := by omega
    have hcolumnReal : ((column.val + 1 : ℕ) : ℝ) ≤ (first.val : ℝ) + (order first : ℝ) := by
      exact_mod_cast hcolumnNat
    have hbaseLower : -lowerGap ≤
        (c * rho - ((column.val + 1 : ℕ) : ℝ)) - (first.val : ℝ) * (rho - 1) := by
      nlinarith [hresidual first]
    have hpowerLower := Real.rpow_le_rpow_of_exponent_le hY
      (show -lowerGap - tau / 10 ≤
        (c * rho - ((column.val + 1 : ℕ) : ℝ)) - (first.val : ℝ) * (rho - 1) - tau / 10 by
          linarith)
    have hcolumnLower : lowerConstant * Y ^ (-lowerGap - tau / 10) / modulus ≤
        |amplitude column| := by
      rw [hidentity column, abs_mul, abs_of_pos (div_pos hscale hmodulus)]
      calc
        _ = (scale / modulus) * ((lower / 2) * Y ^ (-lowerGap - tau / 10)) := by
          dsimp only [lowerConstant]
          ring
        _ ≤ (scale / modulus) * ((lower / 2) *
            Y ^ ((c * rho - ((column.val + 1 : ℕ) : ℝ)) -
              (first.val : ℝ) * (rho - 1) - tau / 10)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpowerLower (by positivity)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hdominant (by positivity)
    calc
      _ ≤ lowerConstant * Y ^ (-lowerGap - tau / 10 - modPower) := hlowerAt
      _ = (lowerConstant * Y ^ (-lowerGap - tau / 10)) / Y ^ modPower := by
        rw [Real.rpow_sub hYpos]
        ring
      _ ≤ (lowerConstant * Y ^ (-lowerGap - tau / 10)) / modulus :=
        div_le_div_of_nonneg_left (by positivity) hmodulus hmodulusHigh
      _ ≤ |amplitude column| := hcolumnLower
      _ ≤ _ := abs_le_finitePowerAmplitude hs amplitude column
  · apply finitePowerAmplitude_le hs
    intro column
    have hraw := separatedPowerColumn_upper
      (base := c * rho - ((column.val + 1 : ℕ) : ℝ))
      (originalPowerGroupedCoefficient order c ell frequency column)
      hY hgapNonneg hupper.le (hcoefficient column)
    have hcolumnPositive : (1 : ℝ) ≤ ((column.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ column.val + 1 by omega)
    have hpowerUpper := Real.rpow_le_rpow_of_exponent_le hY
      (show c * rho - ((column.val + 1 : ℕ) : ℝ) + frequencyPower ≤ (r : ℝ) - 3 by
        linarith)
    rw [hidentity column, abs_mul, abs_of_pos (div_pos hscale hmodulus)]
    calc
      _ ≤ (scale / modulus) * (((d + 1 : ℕ) : ℝ) * upper *
          Y ^ (c * rho - ((column.val + 1 : ℕ) : ℝ) + frequencyPower)) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
      _ ≤ (scale / 1) * (((d + 1 : ℕ) : ℝ) * upper *
          Y ^ (c * rho - ((column.val + 1 : ℕ) : ℝ) + frequencyPower)) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hscale.le (by norm_num) hmodulusLow) (by positivity)
      _ = upperConstant * Y ^ (c * rho - ((column.val + 1 : ℕ) : ℝ) + frequencyPower) := by
        dsimp only [upperConstant]
        ring
      _ ≤ upperConstant * Y ^ ((r : ℝ) - 3) :=
        mul_le_mul_of_nonneg_left hpowerUpper hupperConstant
      _ ≤ Y ^ ((r : ℝ) - 1) := hupperAt
      _ = Y ^ (r - 1) := by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]

end GelfondSarnak.PowerTransfer
