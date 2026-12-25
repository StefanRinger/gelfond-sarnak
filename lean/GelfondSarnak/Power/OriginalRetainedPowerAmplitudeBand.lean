import GelfondSarnak.Power.OriginalRetainedPowerCoefficients

/-! # The actual retained maximum with the original Q^D denominator

The nonzero first position difference pays the target-modulus exponent.
No large-amplitude threshold is assumed: the proved lower growth may be
strictly below one half, as required when c is close to one.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-base, b:sp-powerscales. The literal retained coefficient
maximum grows uniformly after paying the original target bound Q^D≤X^eta.
The actual distinct natural positions, both multiplier scales, Q and D
are chosen only after the threshold. -/
theorem eventually_originalRetainedPowerAmplitude_band
    {c scale epsilon eta rhoUpper : ℝ}
    (hc : 1 < c) (hscale : 0 < scale)
    (hepsilon : 0 ≤ epsilon) (hepsilonOne : epsilon ≤ 1)
    (heta : eta < c - 1) (cutoff r : ℕ) (hcutoff : 0 < cutoff)
    (hr : 2 ≤ r) (hdegree : (c - 1 + epsilon) * rhoUpper < (r : ℝ) - 1) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X rho multiplier : ℝ) (position reference Q D : ℕ),
      X = Y ^ rho → 1 ≤ rho → rho ≤ rhoUpper → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 →
      (position : ℝ) ≤ X ^ epsilon → (reference : ℝ) ≤ X ^ epsilon →
      position ≠ reference → 1 ≤ Q → (Q : ℝ) ^ D ≤ X ^ eta →
      Y ^ ((c - 1 - eta) / 2) ≤ finitePowerAmplitude hcutoff
        (originalRetainedPowerAmplitude c scale cutoff Y multiplier ((Q : ℝ) ^ D) position reference) ∧
      finitePowerAmplitude hcutoff
        (originalRetainedPowerAmplitude c scale cutoff Y multiplier ((Q : ℝ) ^ D) position reference) ≤
          Y ^ (r - 1) := by
  let lower := scale * c * quarterPowerLower (c - 1)
  let upper := originalRetainedPowerCoefficientConstant c scale cutoff
  let growth := c - 1 - eta
  have hcpos : 0 < c := by linarith
  have hlower : 0 < lower := mul_pos (mul_pos hscale hcpos) (quarterPowerLower_pos _)
  have hgrowth : 0 < growth := by dsimp only [growth]; linarith
  have hupper : 0 ≤ upper := Finset.sum_nonneg (fun index _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (quarterPowerUpper_pos _).le) (Nat.cast_nonneg _))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_rpow_le_const_mul_rpow hlower
      (show growth / 2 < growth by linarith),
    Parameters.eventually_const_mul_rpow_le upper hdegree] with Y hY hlowerAt hupperAt
  intro X rho multiplier position reference Q D hscaleEq hrhoLow hrhoHigh hmultiplier
    hellLow hellHigh hposition hreference hne hQ htargetCap
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hYleX : Y ≤ X := by
    rw [hscaleEq]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY hrhoLow
  have hX : 1 ≤ X := hY.trans hYleX
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have htargetOne : (1 : ℝ) ≤ (Q : ℝ) ^ D :=
    one_le_pow₀ (by exact_mod_cast hQ)
  have htargetPos : (0 : ℝ) < (Q : ℝ) ^ D := zero_lt_one.trans_le htargetOne
  have hgap := original_natural_position_gap hne
  have hgapUpper : |(position : ℝ) - (reference : ℝ)| ≤ X ^ epsilon := by
    have hpzero : (0 : ℝ) ≤ position := Nat.cast_nonneg _
    have hrzero : (0 : ℝ) ≤ reference := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · have hscalePower : Y ^ growth ≤ X ^ growth :=
      Real.rpow_le_rpow hYpos.le hYleX hgrowth.le
    have hdenominator : X ^ growth ≤ X ^ (c - 1) / (Q : ℝ) ^ D := by
      apply (le_div_iff₀ htargetPos).mpr
      calc
        _ ≤ X ^ growth * X ^ eta :=
          mul_le_mul_of_nonneg_left htargetCap (Real.rpow_nonneg hXpos.le _)
        _ = X ^ (c - 1) := by
          rw [← Real.rpow_add hXpos]
          congr 1
          dsimp only [growth]
          ring
    calc
      _ ≤ lower * Y ^ growth := hlowerAt
      _ ≤ lower * X ^ growth := mul_le_mul_of_nonneg_left hscalePower hlower.le
      _ ≤ lower * (X ^ (c - 1) / (Q : ℝ) ^ D) :=
        mul_le_mul_of_nonneg_left hdenominator hlower.le
      _ ≤ lower * |(position : ℝ) - (reference : ℝ)| * X ^ (c - 1) / (Q : ℝ) ^ D := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgap hlower.le) (Real.rpow_nonneg hXpos.le (c - 1))
        have hd := div_le_div_of_nonneg_right hh htargetPos.le
        simpa only [mul_one, mul_div_assoc] using hd
      _ ≤ _ := originalRetainedPowerAmplitude_lower hcpos hscale cutoff hcutoff position reference
        hXpos hYpos hmultiplier htargetPos hellLow hellHigh
  · apply finitePowerAmplitude_le hcutoff
    intro index
    have hbound := originalRetainedPowerAmplitude_abs_bound c scale epsilon cutoff position reference
      hX hYpos hmultiplier htargetPos hepsilonOne hellLow hellHigh hposition hreference index
    have hXpower : X ^ (c - 1 + epsilon) ≤ Y ^ ((c - 1 + epsilon) * rhoUpper) := by
      rw [hscaleEq, ← Real.rpow_mul hYpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hY
      have hh := mul_le_mul_of_nonneg_left hrhoHigh (show 0 ≤ c - 1 + epsilon by linarith)
      nlinarith
    calc
      _ ≤ upper * |(position : ℝ) - (reference : ℝ)| * X ^ (c - 1) / (Q : ℝ) ^ D := hbound
      _ ≤ upper * |(position : ℝ) - (reference : ℝ)| * X ^ (c - 1) :=
        div_le_self (by positivity) htargetOne
      _ ≤ upper * X ^ epsilon * X ^ (c - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgapUpper hupper)
          (Real.rpow_nonneg hXpos.le _)
      _ = upper * X ^ (c - 1 + epsilon) := by
        rw [mul_assoc, ← Real.rpow_add hXpos]
        congr 1
        ring
      _ ≤ upper * Y ^ ((c - 1 + epsilon) * rhoUpper) :=
        mul_le_mul_of_nonneg_left hXpower hupper
      _ ≤ Y ^ ((r : ℝ) - 1) := hupperAt
      _ = _ := by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]

end GelfondSarnak.PowerTransfer
