import GelfondSarnak.Power.OriginalTaylorTypeIIUniform
import GelfondSarnak.Power.AmplitudeMaximum

/-! # Actual coefficients of the original shifted-power approximation

The finite phase is the literal outer Taylor expansion in the original
position. Its maximum comes from the actual coefficients; the zeroth
coefficient supplies the lower bound uniformly before every moving shift.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-pbox. The actual normalized coefficient of the
position order h in the original shifted power. -/
def originalShiftedPowerAmplitude (c scale : ℝ) (cutoff : ℕ)
    (Y multiplier position : ℝ) (index : Fin (cutoff + 1)) : ℝ :=
  scale * powerBinomial c index.val * (multiplier * Y) ^ (c - (index.val : ℝ)) * position ^ index.val

/-- Paper: b:sp-pbox. The complete actual coefficient family
represents exactly the genuine first position Taylor expansion. -/
theorem originalShiftedPowerAmplitude_phase (c scale : ℝ) (cutoff : ℕ)
    {Y multiplier position x : ℝ} (hY : 0 < Y) (hmultiplier : 0 < multiplier)
    (hx : 0 ≤ x) :
    scaledFinitePowerJet (c + 1) (originalShiftedPowerAmplitude c scale cutoff Y multiplier position) Y 0 x =
      powerPositionTaylor c scale cutoff x multiplier position 0 := by
  rw [scaledFinitePowerJet_zero]
  have hexponent (index : Fin (cutoff + 1)) :
      c + 1 - ((index.val + 1 : ℕ) : ℝ) = c - (index.val : ℝ) := by push_cast; ring
  simp_rw [hexponent, originalShiftedPowerAmplitude, Real.mul_rpow hmultiplier.le hY.le]
  have hsum :
      (∑ index : Fin (cutoff + 1),
        (scale * powerBinomial c index.val *
          (multiplier ^ (c - (index.val : ℝ)) * Y ^ (c - (index.val : ℝ))) * position ^ index.val) *
            (x / Y) ^ (c - (index.val : ℝ))) =
      ∑ index : Fin (cutoff + 1), position ^ index.val * scale * powerBinomial c index.val *
        multiplier ^ (c - (index.val : ℝ)) * x ^ (c - (index.val : ℝ)) := by
    apply Finset.sum_congr rfl
    intro index _
    have hpower := original_power_scaling hY hx (c - (index.val : ℝ))
    calc
      _ = position ^ index.val * scale * powerBinomial c index.val *
          multiplier ^ (c - (index.val : ℝ)) *
            (Y ^ (c - (index.val : ℝ)) * (x / Y) ^ (c - (index.val : ℝ))) := by ring
      _ = _ := by rw [hpower]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun j => position ^ j * scale * powerBinomial c j *
    multiplier ^ (c - (j : ℝ)) * x ^ (c - (j : ℝ)))]
  simpa only [add_zero] using
    (powerPositionTaylor_eq c scale cutoff (center := x) (position := position) (z := 0)
      hmultiplier.le (by simpa only [add_zero] using hx)).symm

/-- Paper: b:sp-powerscales. Each actual coefficient has the
exact original ell and X factors before any amplitude estimate. -/
theorem originalShiftedPowerAmplitude_normalized (c scale : ℝ) (cutoff : ℕ)
    {X Y multiplier position : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hmultiplier : 0 < multiplier) (index : Fin (cutoff + 1)) :
    originalShiftedPowerAmplitude c scale cutoff Y multiplier position index =
      scale * powerBinomial c index.val *
        normalizedPowerMultiplier X Y multiplier ^ (c - (index.val : ℝ)) *
          X ^ (c - (index.val : ℝ)) * position ^ index.val := by
  have hell := normalizedPowerMultiplier_pos hX hY hmultiplier
  have hpower : (multiplier * Y) ^ (c - (index.val : ℝ)) =
      normalizedPowerMultiplier X Y multiplier ^ (c - (index.val : ℝ)) *
        X ^ (c - (index.val : ℝ)) := by
    rw [← Real.mul_rpow hell.le hX.le, normalizedPowerMultiplier_mul_scale hX.ne']
  unfold originalShiftedPowerAmplitude
  rw [hpower]
  ring

/-- A fixed sum of the actual coefficient prefactors on the original multiplier box. -/
def originalShiftedPowerCoefficientConstant (c scale : ℝ) (cutoff : ℕ) : ℝ :=
  ∑ index : Fin (cutoff + 1),
    |scale| * |powerBinomial c index.val| * quarterPowerUpper (c - (index.val : ℝ))

/-- Paper: b:sp-pbox. The actual growing position cap bounds
every original coefficient, with no amplitude hypothesis. -/
theorem originalShiftedPowerAmplitude_abs_bound (c scale epsilon : ℝ) (cutoff : ℕ)
    {X Y multiplier position : ℝ} (hX : 1 ≤ X) (hY : 0 < Y)
    (hmultiplier : 0 < multiplier) (hepsilon : epsilon ≤ 1)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4)
    (hposition : |position| ≤ X ^ epsilon) (index : Fin (cutoff + 1)) :
    |originalShiftedPowerAmplitude c scale cutoff Y multiplier position index| ≤
      originalShiftedPowerCoefficientConstant c scale cutoff * X ^ c := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hell := normalizedPowerMultiplier_pos hXpos hY hmultiplier
  have hpositionPower : |position| ^ index.val ≤ X ^ (epsilon * (index.val : ℝ)) := by
    calc
      _ ≤ (X ^ epsilon) ^ index.val := pow_le_pow_left₀ (abs_nonneg position) hposition _
      _ = _ := Parameters.rpow_nat_power hXpos.le _ _
  have hpower : X ^ (c - (index.val : ℝ)) * |position| ^ index.val ≤ X ^ c := by
    calc
      _ ≤ X ^ (c - (index.val : ℝ)) * X ^ (epsilon * (index.val : ℝ)) :=
        mul_le_mul_of_nonneg_left hpositionPower (Real.rpow_nonneg hXpos.le _)
      _ = X ^ (c - (index.val : ℝ) + epsilon * (index.val : ℝ)) :=
        (Real.rpow_add hXpos _ _).symm
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hX
        have h := mul_le_mul_of_nonneg_right hepsilon (Nat.cast_nonneg index.val : (0 : ℝ) ≤ index.val)
        linarith
  have hconstant : |scale| * |powerBinomial c index.val| * quarterPowerUpper (c - (index.val : ℝ)) ≤
      originalShiftedPowerCoefficientConstant c scale cutoff :=
    Finset.single_le_sum
      (f := fun other : Fin (cutoff + 1) =>
        |scale| * |powerBinomial c other.val| * quarterPowerUpper (c - (other.val : ℝ)))
      (fun other _ => mul_nonneg
        (mul_nonneg (abs_nonneg scale) (abs_nonneg _)) (quarterPowerUpper_pos _).le)
      (Finset.mem_univ index)
  rw [originalShiftedPowerAmplitude_normalized c scale cutoff hXpos hY hmultiplier index]
  simp only [abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg hell.le _),
    abs_of_nonneg (Real.rpow_nonneg hXpos.le _)]
  calc
    _ = (|scale| * |powerBinomial c index.val|) *
        (normalizedPowerMultiplier X Y multiplier ^ (c - (index.val : ℝ)) *
          (X ^ (c - (index.val : ℝ)) * |position| ^ index.val)) := by ring
    _ ≤ (|scale| * |powerBinomial c index.val|) *
        (quarterPowerUpper (c - (index.val : ℝ)) * X ^ c) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (rpow_quarter_box hellLow hellHigh _).2 hpower
          (mul_nonneg (Real.rpow_nonneg hXpos.le _) (pow_nonneg (abs_nonneg position) _))
          (quarterPowerUpper_pos _).le)
        (mul_nonneg (abs_nonneg scale) (abs_nonneg _))
    _ = (|scale| * |powerBinomial c index.val| * quarterPowerUpper (c - (index.val : ℝ))) * X ^ c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg hXpos.le _)

/-- Paper: b:sp-pbox. The actual h=0 coefficient supplies a
positive lower bound for the literal coefficient maximum. -/
theorem originalShiftedPowerAmplitude_lower (c : ℝ) {scale : ℝ} (hscale : 0 < scale)
    (cutoff : ℕ) {X Y multiplier position : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hmultiplier : 0 < multiplier)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4) :
    scale * quarterPowerLower c * X ^ c ≤
      finitePowerAmplitude (Nat.succ_pos cutoff)
        (originalShiftedPowerAmplitude c scale cutoff Y multiplier position) := by
  let zero : Fin (cutoff + 1) := ⟨0, Nat.succ_pos cutoff⟩
  have hz := abs_le_finitePowerAmplitude (Nat.succ_pos cutoff)
    (originalShiftedPowerAmplitude c scale cutoff Y multiplier position) zero
  have hbinomial : powerBinomial c 0 = 1 := by simp [powerBinomial, fallingCoefficient]
  rw [originalShiftedPowerAmplitude_normalized c scale cutoff hX hY hmultiplier zero] at hz
  have hell := normalizedPowerMultiplier_pos hX hY hmultiplier
  have hzero : originalShiftedPowerAmplitude c scale cutoff Y multiplier position zero =
      scale * normalizedPowerMultiplier X Y multiplier ^ c * X ^ c := by
    rw [originalShiftedPowerAmplitude_normalized c scale cutoff hX hY hmultiplier zero]
    simp only [zero, Nat.cast_zero, sub_zero, hbinomial, pow_zero, mul_one]
  have hzeropos : 0 < scale * normalizedPowerMultiplier X Y multiplier ^ c * X ^ c := by positivity
  have hz' : scale * normalizedPowerMultiplier X Y multiplier ^ c * X ^ c ≤
      finitePowerAmplitude (Nat.succ_pos cutoff)
        (originalShiftedPowerAmplitude c scale cutoff Y multiplier position) := by
    simpa only [zero, Nat.cast_zero, sub_zero, hbinomial, pow_zero, mul_one,
      abs_of_pos hzeropos] using hz
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_quarter_box hellLow hellHigh c).1 hscale.le)
    (Real.rpow_nonneg hX.le c)).trans hz'

/-- Paper: b:sp-pbox, b:sp-analytic. The literal maximum of the
actual shifted-power coefficients lies in the proved large-amplitude
window uniformly before the original multiplier and growing position.
Only explicit original scale and coefficient caps occur in the head. -/
theorem eventually_originalShiftedPowerAmplitude_band {c scale epsilon rhoUpper : ℝ}
    (hc : 1 < c) (hscale : 0 < scale) (hepsilon : epsilon ≤ 1)
    (cutoff r : ℕ) (hr : 2 ≤ r) (hdegree : c * rhoUpper < (r : ℝ) - 1) :
    ∀ᶠ Y : ℝ in atTop, ∀ X rho multiplier position : ℝ,
      X = Y ^ rho → 1 ≤ rho → rho ≤ rhoUpper → 0 < multiplier →
      (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier →
      normalizedPowerMultiplier X Y multiplier ≤ 4 → |position| ≤ X ^ epsilon →
      Y ^ (1 / 2 : ℝ) < finitePowerAmplitude (Nat.succ_pos cutoff)
        (originalShiftedPowerAmplitude c scale cutoff Y multiplier position) ∧
      finitePowerAmplitude (Nat.succ_pos cutoff)
        (originalShiftedPowerAmplitude c scale cutoff Y multiplier position) ≤ Y ^ (r - 1) := by
  let lower := scale * quarterPowerLower c
  let upper := originalShiftedPowerCoefficientConstant c scale cutoff
  have hlower : 0 < lower := mul_pos hscale (quarterPowerLower_pos c)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Parameters.eventually_rpow_le_const_mul_rpow hlower (show (3 / 4 : ℝ) < c by linarith),
    Parameters.eventually_const_mul_rpow_le upper hdegree] with Y hY hlowerAt hupperAt
  intro X rho multiplier position hscaleEq hrhoLow hrhoHigh hmultiplier hellLow hellHigh hposition
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hYleX : Y ≤ X := by
    rw [hscaleEq]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY.le hrhoLow
  have hX : 1 ≤ X := hY.le.trans hYleX
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  constructor
  · have hXpower : Y ^ c ≤ X ^ c := Real.rpow_le_rpow hYpos.le hYleX (by linarith)
    calc
      _ < Y ^ (3 / 4 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hY (by norm_num)
      _ ≤ lower * Y ^ c := hlowerAt
      _ ≤ lower * X ^ c := mul_le_mul_of_nonneg_left hXpower hlower.le
      _ ≤ _ := originalShiftedPowerAmplitude_lower c hscale cutoff hXpos hYpos
        hmultiplier hellLow hellHigh
  · apply finitePowerAmplitude_le (Nat.succ_pos cutoff)
    intro index
    have hbound := originalShiftedPowerAmplitude_abs_bound c scale epsilon cutoff hX hYpos
      hmultiplier hepsilon hellLow hellHigh hposition index
    have hupperNonneg : 0 ≤ upper := Finset.sum_nonneg (fun other _ =>
      mul_nonneg (mul_nonneg (abs_nonneg scale) (abs_nonneg _)) (quarterPowerUpper_pos _).le)
    have hXpower : X ^ c ≤ Y ^ (c * rhoUpper) := by
      rw [hscaleEq, ← Real.rpow_mul hYpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hY.le
      have h := mul_le_mul_of_nonneg_left hrhoHigh (show 0 ≤ c by linarith)
      nlinarith
    calc
      _ ≤ upper * X ^ c := hbound
      _ ≤ upper * Y ^ (c * rhoUpper) := mul_le_mul_of_nonneg_left hXpower hupperNonneg
      _ ≤ Y ^ ((r : ℝ) - 1) := hupperAt
      _ = Y ^ (r - 1) := by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]

end GelfondSarnak.PowerTransfer
