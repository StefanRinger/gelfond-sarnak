import GelfondSarnak.Power.TypeIRowAmplitudes
import GelfondSarnak.Power.FixedPositivePowerBounds
import GelfondSarnak.Parameters.Epsilon

/-! # Actual Type-I power coefficient bounds before frequency selection

Fixed minima and maxima cover precisely the positive Taylor columns.
The scale identity then gives the original lower and upper coefficient
powers. In particular a genuine nonzero frequency supplies a genuine
lower bound for the actual maximum amplitude, without cancellation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The fixed binomial lower factor over the actual positive column family. -/
def typeIPowerBinomialLower (c : ℝ) (s : ℕ) : ℝ :=
  Parameters.positiveMinimum ((Finset.univ : Finset (Fin s)).toList.map
    (fun index => |powerBinomial c (index.val + 1)|))

/-- The fixed binomial upper factor, also defined for the empty family. -/
def typeIPowerBinomialUpper (c : ℝ) (s : ℕ) : ℝ :=
  1 + ∑ index : Fin s, |powerBinomial c (index.val + 1)|

/-- Paper: b:sp-powerscales. Nonintegrality supplies a fixed positive
lower factor for all actual Type-I Taylor columns. -/
theorem typeIPowerBinomialLower_pos {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (s : ℕ) :
    0 < typeIPowerBinomialLower c s := by
  apply Parameters.positiveMinimum_pos
  intro value hvalue
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hvalue
  exact abs_pos.mpr (powerBinomial_ne_zero hc (index.val + 1))

/-- Paper: b:sp-powerscales. The fixed lower factor is below every
actual positive-column binomial coefficient. -/
theorem typeIPowerBinomialLower_le {s : ℕ} (c : ℝ) (index : Fin s) :
    typeIPowerBinomialLower c s ≤ |powerBinomial c (index.val + 1)| := by
  apply Parameters.positiveMinimum_le
  exact List.mem_map.mpr ⟨index, by simp, rfl⟩

/-- Paper: b:sp-powerscales. The fixed upper factor dominates every
actual positive-column binomial coefficient. -/
theorem typeIPowerBinomial_le_upper {s : ℕ} (c : ℝ) (index : Fin s) :
    |powerBinomial c (index.val + 1)| ≤ typeIPowerBinomialUpper c s := by
  have h := Finset.single_le_sum (fun index _ => abs_nonneg (powerBinomial c (index.val + 1)))
    (Finset.mem_univ index)
  unfold typeIPowerBinomialUpper
  linarith

/-- Paper: b:sp-powerscales. The common Type-I upper coefficient
factor is positive before the original scale and frequency are supplied. -/
theorem typeIPowerBinomialUpper_pos (c : ℝ) (s : ℕ) :
    0 < typeIPowerBinomialUpper c s := by
  have hsum : 0 ≤ ∑ index : Fin s, |powerBinomial c (index.val + 1)| :=
    Finset.sum_nonneg (fun index _ => abs_nonneg _)
  unfold typeIPowerBinomialUpper
  linarith

/-- The fixed lower factor in the original Type-I amplitude comparison. -/
def typeIPowerCoefficientLower (c scale : ℝ) (s : ℕ) : ℝ :=
  |scale| * typeIPowerBinomialLower c s * quarterPowerLower c

/-- The fixed upper factor in the original Type-I amplitude comparison. -/
def typeIPowerCoefficientUpper (c scale : ℝ) (s : ℕ) : ℝ :=
  |scale| * typeIPowerBinomialUpper c s * quarterPowerUpper c

/-- Paper: b:sp-powerscales. The genuine nonzero input scale and
nonintegral exponent give a strictly positive fixed lower amplitude factor. -/
theorem typeIPowerCoefficientLower_pos {c scale : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hscale : scale ≠ 0) (s : ℕ) :
    0 < typeIPowerCoefficientLower c scale s :=
  mul_pos (mul_pos (abs_pos.mpr hscale) (typeIPowerBinomialLower_pos hc s))
    (quarterPowerLower_pos c)

/-- Paper: b:sp-powerscales. The true absolute coefficient retains
its original denominator and the literal normalized multiplier factor. -/
theorem typeIPowerRowAmplitude_abs_scale_formula {s : ℕ}
    (c scale modulus : ℝ) (frequency : Fin s → ℤ) (index : Fin s)
    {X Y multiplier rho : ℝ} (hY : 0 < Y) (hmultiplier : 0 < multiplier)
    (hmodulus : 0 < modulus) (hscale : X = Y ^ rho) :
    |typeIPowerRowAmplitude c scale modulus Y multiplier frequency index| =
      |(frequency index : ℝ)| * |scale| * |powerBinomial c (index.val + 1)| *
        (normalizedPowerMultiplier X Y multiplier) ^ c *
          Y ^ (c * rho - (index.val + 1 : ℕ)) / modulus := by
  have hzero : powerBinomial c 0 = 1 := by simp [powerBinomial, fallingCoefficient]
  have hX : 0 < X := hscale.symm ▸ Real.rpow_pos_of_pos hY rho
  have hell := normalizedPowerMultiplier_pos hX hY hmultiplier
  have hidentity := originalPowerRowAmplitude_eq_scale_factors c scale modulus
    0 (index.val + 1) (frequency index) hY hmultiplier hscale
  change |originalPowerRowAmplitude c scale modulus Y multiplier 0
    (index.val + 1) (frequency index)| = _
  rw [hidentity]
  simp only [Nat.cast_zero, sub_zero, hzero, mul_one, abs_div, abs_mul,
    abs_of_pos hmodulus, abs_of_nonneg (Real.rpow_nonneg hell.le c),
    abs_of_nonneg (Real.rpow_nonneg hY.le (c * rho - (index.val + 1 : ℕ)))]

/-- Paper: b:sp-powerscales. Every actual Type-I coefficient obeys
the original scale bounds. Constants are fixed before the frequency,
normalized multiplier and ratio of the original scales. -/
theorem typeIPowerRowAmplitude_bounds {s : ℕ} {c scale modulus : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (frequency : Fin s → ℤ) (index : Fin s)
    {X Y multiplier rho : ℝ} (hY : 1 ≤ Y) (hmultiplier : 0 < multiplier)
    (hmodulus : 0 < modulus) (hscale : X = Y ^ rho)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4) :
    |(frequency index : ℝ)| * typeIPowerCoefficientLower c scale s *
        Y ^ (c * rho - (s : ℝ)) / modulus ≤
      |typeIPowerRowAmplitude c scale modulus Y multiplier frequency index| ∧
    |typeIPowerRowAmplitude c scale modulus Y multiplier frequency index| ≤
      |(frequency index : ℝ)| * typeIPowerCoefficientUpper c scale s *
        Y ^ (c * rho - 1) / modulus := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hell := rpow_quarter_box hellLow hellHigh c
  have hellPower : 0 ≤ (normalizedPowerMultiplier X Y multiplier) ^ c :=
    (quarterPowerLower_pos c).le.trans hell.1
  have hbinLow := typeIPowerBinomialLower_le c index
  have hbinHigh := typeIPowerBinomial_le_upper c index
  have hbinPos := typeIPowerBinomialLower_pos hc s
  have hbinUpperPos := typeIPowerBinomialUpper_pos c s
  have hellUpperPos := quarterPowerUpper_pos c
  have hjUpper : (index.val + 1 : ℝ) ≤ s := by exact_mod_cast (show index.val + 1 ≤ s by omega)
  have hjLower : (1 : ℝ) ≤ index.val + 1 := by
    linarith [(Nat.cast_nonneg index.val : (0 : ℝ) ≤ index.val)]
  have hpowerLow : Y ^ (c * rho - (s : ℝ)) ≤
      Y ^ (c * rho - (index.val + 1 : ℕ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by push_cast; linarith)
  have hpowerHigh : Y ^ (c * rho - (index.val + 1 : ℕ)) ≤ Y ^ (c * rho - 1) :=
    Real.rpow_le_rpow_of_exponent_le hY (by push_cast; linarith)
  rw [typeIPowerRowAmplitude_abs_scale_formula c scale modulus frequency index
    hYpos hmultiplier hmodulus hscale]
  unfold typeIPowerCoefficientLower typeIPowerCoefficientUpper
  constructor
  · apply div_le_div_of_nonneg_right _ hmodulus.le
    have hbin := mul_le_mul_of_nonneg_left hbinLow
      (mul_nonneg (abs_nonneg (frequency index : ℝ)) (abs_nonneg scale))
    have hbase := mul_le_mul hbin hell.1 (quarterPowerLower_pos c).le (by positivity)
    have hvalue := mul_le_mul hbase hpowerLow
      (Real.rpow_nonneg hYpos.le _) (by positivity)
    simpa only [mul_assoc] using hvalue
  · apply div_le_div_of_nonneg_right _ hmodulus.le
    have hbin := mul_le_mul_of_nonneg_left hbinHigh
      (mul_nonneg (abs_nonneg (frequency index : ℝ)) (abs_nonneg scale))
    have hbase := mul_le_mul hbin hell.2 (by positivity) (by positivity)
    have hvalue := mul_le_mul hbase hpowerHigh
      (Real.rpow_nonneg hYpos.le _) (by positivity)
    simpa only [mul_assoc] using hvalue

/-- Paper: b:sp-powerscales, b:sp-adm. The actual Type-I maximum
has the original nonzero-test lower bound and the genuine frequency-cutoff
upper bound. This is a proved coefficient comparison, not an assumed
near-integer or nonresonance estimate. -/
theorem typeIPowerAmplitude_bounds {s : ℕ} (hs : 0 < s)
    {c scale modulus : ℝ} (hc : c ∉ Set.range (Int.cast : ℤ → ℝ))
    (frequency : Fin s → ℤ) (hfrequency : frequency ≠ 0)
    {H X Y multiplier rho : ℝ} (hH : 0 ≤ H) (hY : 1 ≤ Y)
    (hmultiplier : 0 < multiplier) (hmodulus : 0 < modulus) (hscale : X = Y ^ rho)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4)
    (hcutoff : ∀ index, |(frequency index : ℝ)| ≤ H) :
    typeIPowerCoefficientLower c scale s * Y ^ (c * rho - (s : ℝ)) / modulus ≤
      finitePowerAmplitude hs (typeIPowerRowAmplitude c scale modulus Y multiplier frequency) ∧
    finitePowerAmplitude hs (typeIPowerRowAmplitude c scale modulus Y multiplier frequency) ≤
      H * typeIPowerCoefficientUpper c scale s * Y ^ (c * rho - 1) / modulus := by
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hbound (index : Fin s) := typeIPowerRowAmplitude_bounds (scale := scale) hc frequency index
    hY hmultiplier hmodulus hscale hellLow hellHigh
  have hlow : 0 ≤ typeIPowerCoefficientLower c scale s := by
    unfold typeIPowerCoefficientLower
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (typeIPowerBinomialLower_pos hc s).le)
      (quarterPowerLower_pos c).le
  have hupp : 0 ≤ typeIPowerCoefficientUpper c scale s := by
    unfold typeIPowerCoefficientUpper
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (typeIPowerBinomialUpper_pos c s).le)
      (quarterPowerUpper_pos c).le
  constructor
  · have hexists : ∃ index, frequency index ≠ 0 := by
      by_contra h
      push_neg at h
      exact hfrequency (funext h)
    obtain ⟨index, hindex⟩ := hexists
    have hinteger : (1 : ℝ) ≤ |(frequency index : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |frequency index| from
        Int.one_le_abs hindex)
    calc
      _ ≤ |(frequency index : ℝ)| * typeIPowerCoefficientLower c scale s *
          Y ^ (c * rho - (s : ℝ)) / modulus := by
        have h := mul_le_mul_of_nonneg_right hinteger
          (mul_nonneg hlow (Real.rpow_nonneg hYpos.le (c * rho - (s : ℝ))))
        apply div_le_div_of_nonneg_right _ hmodulus.le
        simpa only [one_mul, mul_assoc] using h
      _ ≤ |typeIPowerRowAmplitude c scale modulus Y multiplier frequency index| := (hbound index).1
      _ ≤ _ := abs_le_finitePowerAmplitude hs _ index
  · apply finitePowerAmplitude_le hs
    intro index
    exact (hbound index).2.trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hcutoff index) hupp)
          (Real.rpow_nonneg hYpos.le _)) hmodulus.le)

end GelfondSarnak.PowerTransfer
