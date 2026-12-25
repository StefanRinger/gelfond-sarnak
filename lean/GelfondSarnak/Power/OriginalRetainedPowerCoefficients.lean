import GelfondSarnak.Power.OriginalShiftedPowerCoefficients

/-! # Actual retained power-difference coefficients

The original h=0 terms cancel exactly. Every remaining coefficient keeps
the actual difference of position powers and the original target modulus.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-pbox, b:sp-base. The actual positive-order coefficient
of a retained difference, divided by its original target modulus. -/
def originalRetainedPowerAmplitude (c scale : ℝ) (cutoff : ℕ)
    (Y multiplier target : ℝ) (position reference : ℕ) (index : Fin cutoff) : ℝ :=
  (scale / target) * powerBinomial c (index.val + 1) *
    (multiplier * Y) ^ (c - ((index.val + 1 : ℕ) : ℝ)) *
      ((position : ℝ) ^ (index.val + 1) - (reference : ℝ) ^ (index.val + 1))

/-- Paper: b:sp-pbox. The constant position terms disappear by an exact finite-sum identity.
-/
theorem originalRetainedPowerAmplitude_phase (c scale : ℝ) (cutoff : ℕ)
    (Y multiplier target : ℝ) (position reference : ℕ) (x : ℝ) :
    scaledFinitePowerJet c
      (originalRetainedPowerAmplitude c scale cutoff Y multiplier target position reference) Y 0 x =
      (scaledFinitePowerJet (c + 1)
        (originalShiftedPowerAmplitude c scale cutoff Y multiplier position) Y 0 x -
       scaledFinitePowerJet (c + 1)
        (originalShiftedPowerAmplitude c scale cutoff Y multiplier reference) Y 0 x) / target := by
  let term (j : ℕ) (index : Fin (cutoff + 1)) : ℝ :=
    originalShiftedPowerAmplitude c scale cutoff Y multiplier j index *
      (x / Y) ^ (c + 1 - ((index.val + 1 : ℕ) : ℝ))
  have hzero : term position 0 = term reference 0 := by
    simp only [term, originalShiftedPowerAmplitude, Fin.val_zero, pow_zero, mul_one]
  rw [scaledFinitePowerJet_zero, scaledFinitePowerJet_zero, scaledFinitePowerJet_zero]
  change _ = ((∑ index, term position index) - (∑ index, term reference index)) / target
  rw [Fin.sum_univ_succ (term position), Fin.sum_univ_succ (term reference), hzero]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro index _
  have hsuc : index.succ.val = index.val + 1 := Fin.val_succ index
  have he : c + 1 - (((index.val + 1 + 1 : ℕ)) : ℝ) =
      c - ((index.val + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  dsimp only [term, originalRetainedPowerAmplitude, originalShiftedPowerAmplitude]
  rw [hsuc, he]
  ring

/-- Paper: b:sp-pbox. A difference of powers retains the exact
position gap, including for the first power and coincident positions. -/
theorem original_position_power_difference_bound (order : ℕ) {x y B : ℝ}
    (hB : 0 ≤ B) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x ^ (order + 1) - y ^ (order + 1)| ≤
      ((order + 1 : ℕ) : ℝ) * |x - y| * B ^ order := by
  induction order with
  | zero => simp
  | succ order ih =>
      have hidentity : x ^ (order + 1 + 1) - y ^ (order + 1 + 1) =
          (x - y) * x ^ (order + 1) + y * (x ^ (order + 1) - y ^ (order + 1)) := by
        simp only [pow_succ]
        ring
      rw [hidentity]
      calc
        _ ≤ |(x - y) * x ^ (order + 1)| + |y * (x ^ (order + 1) - y ^ (order + 1))| := abs_add_le _ _
        _ = |x - y| * |x| ^ (order + 1) + |y| * |x ^ (order + 1) - y ^ (order + 1)| := by
          rw [abs_mul, abs_mul, abs_pow]
        _ ≤ |x - y| * B ^ (order + 1) +
            B * (((order + 1 : ℕ) : ℝ) * |x - y| * B ^ order) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (abs_nonneg _))
            (mul_le_mul hy ih (abs_nonneg _) hB)
        _ = _ := by
          simp only [pow_succ, Nat.cast_add, Nat.cast_one]
          ring

/-- Paper: b:sp-base. Two different actual natural positions have
an absolute real gap at least one. -/
theorem original_natural_position_gap {position reference : ℕ} (hne : position ≠ reference) :
    1 ≤ |(position : ℝ) - (reference : ℝ)| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh : (position : ℝ) + 1 ≤ reference := by
      exact_mod_cast (show position + 1 ≤ reference by omega)
    rw [abs_of_nonpos (by linarith : (position : ℝ) - (reference : ℝ) ≤ 0)]
    linarith
  · have hh : (reference : ℝ) + 1 ≤ position := by
      exact_mod_cast (show reference + 1 ≤ position by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ (position : ℝ) - (reference : ℝ))]
    linarith

/-- Paper: b:sp-powerscales. The original target denominator and
the exact normalized multiplier are both preserved coefficientwise. -/
theorem originalRetainedPowerAmplitude_normalized (c scale : ℝ) (cutoff : ℕ)
    {X Y multiplier target : ℝ} (position reference : ℕ)
    (hX : 0 < X) (hY : 0 < Y) (hmultiplier : 0 < multiplier) (index : Fin cutoff) :
    originalRetainedPowerAmplitude c scale cutoff Y multiplier target position reference index =
      (scale / target) * powerBinomial c (index.val + 1) *
        normalizedPowerMultiplier X Y multiplier ^ (c - ((index.val + 1 : ℕ) : ℝ)) *
          X ^ (c - ((index.val + 1 : ℕ) : ℝ)) *
            ((position : ℝ) ^ (index.val + 1) - (reference : ℝ) ^ (index.val + 1)) := by
  have hell := normalizedPowerMultiplier_pos hX hY hmultiplier
  have hpower : (multiplier * Y) ^ (c - ((index.val + 1 : ℕ) : ℝ)) =
      normalizedPowerMultiplier X Y multiplier ^ (c - ((index.val + 1 : ℕ) : ℝ)) *
        X ^ (c - ((index.val + 1 : ℕ) : ℝ)) := by
    rw [← Real.mul_rpow hell.le hX.le, normalizedPowerMultiplier_mul_scale hX.ne']
  unfold originalRetainedPowerAmplitude
  rw [hpower]
  ring

/-- The fixed coefficient prefactor, before any actual position or modulus. -/
def originalRetainedPowerCoefficientConstant (c scale : ℝ) (cutoff : ℕ) : ℝ :=
  ∑ index : Fin cutoff, |scale| * |powerBinomial c (index.val + 1)| *
    quarterPowerUpper (c - ((index.val + 1 : ℕ) : ℝ)) * ((index.val + 1 : ℕ) : ℝ)

/-- Paper: b:sp-pbox. Every actual coefficient retains the factor
|position-reference|/target in its uniform upper bound. -/
theorem originalRetainedPowerAmplitude_abs_bound (c scale epsilon : ℝ) (cutoff : ℕ)
    {X Y multiplier target : ℝ} (position reference : ℕ)
    (hX : 1 ≤ X) (hY : 0 < Y) (hmultiplier : 0 < multiplier)
    (htarget : 0 < target) (hepsilon : epsilon ≤ 1)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4)
    (hposition : (position : ℝ) ≤ X ^ epsilon)
    (hreference : (reference : ℝ) ≤ X ^ epsilon) (index : Fin cutoff) :
    |originalRetainedPowerAmplitude c scale cutoff Y multiplier target position reference index| ≤
      originalRetainedPowerCoefficientConstant c scale cutoff *
        |(position : ℝ) - (reference : ℝ)| * X ^ (c - 1) / target := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hell := normalizedPowerMultiplier_pos hXpos hY hmultiplier
  have hdifference := original_position_power_difference_bound index.val
    (Real.rpow_nonneg hXpos.le epsilon)
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hposition)
    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hreference)
  have hpower : X ^ (c - ((index.val + 1 : ℕ) : ℝ)) * (X ^ epsilon) ^ index.val ≤ X ^ (c - 1) := by
    rw [Parameters.rpow_nat_power hXpos.le, ← Real.rpow_add hXpos]
    apply Real.rpow_le_rpow_of_exponent_le hX
    have hh := mul_le_mul_of_nonneg_right hepsilon (Nat.cast_nonneg index.val : (0 : ℝ) ≤ index.val)
    push_cast
    linarith
  have hconstant : |scale| * |powerBinomial c (index.val + 1)| *
      quarterPowerUpper (c - ((index.val + 1 : ℕ) : ℝ)) * ((index.val + 1 : ℕ) : ℝ) ≤
      originalRetainedPowerCoefficientConstant c scale cutoff :=
    Finset.single_le_sum
      (f := fun other : Fin cutoff =>
        |scale| * |powerBinomial c (other.val + 1)| *
          quarterPowerUpper (c - ((other.val + 1 : ℕ) : ℝ)) * ((other.val + 1 : ℕ) : ℝ))
      (fun other _ => by
        exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (quarterPowerUpper_pos _).le) (Nat.cast_nonneg _)) (Finset.mem_univ index)
  rw [originalRetainedPowerAmplitude_normalized c scale cutoff position reference hXpos hY hmultiplier index]
  simp only [abs_mul, abs_div, abs_of_pos htarget,
    abs_of_nonneg (Real.rpow_nonneg hell.le _), abs_of_nonneg (Real.rpow_nonneg hXpos.le _)]
  calc
    _ ≤ (|scale| / target) * |powerBinomial c (index.val + 1)| *
        quarterPowerUpper (c - ((index.val + 1 : ℕ) : ℝ)) *
        X ^ (c - ((index.val + 1 : ℕ) : ℝ)) *
        (((index.val + 1 : ℕ) : ℝ) * |(position : ℝ) - (reference : ℝ)| * (X ^ epsilon) ^ index.val) := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXpos.le _)
        exact mul_le_mul_of_nonneg_left (rpow_quarter_box hellLow hellHigh _).2 (by positivity)
      · exact hdifference
      · exact abs_nonneg _
      · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) htarget.le) (abs_nonneg _))
          (quarterPowerUpper_pos _).le) (Real.rpow_nonneg hXpos.le _)
    _ = (|scale| * |powerBinomial c (index.val + 1)| *
        quarterPowerUpper (c - ((index.val + 1 : ℕ) : ℝ)) * ((index.val + 1 : ℕ) : ℝ)) *
        |(position : ℝ) - (reference : ℝ)| *
        (X ^ (c - ((index.val + 1 : ℕ) : ℝ)) * (X ^ epsilon) ^ index.val) / target := by ring
    _ ≤ (|scale| * |powerBinomial c (index.val + 1)| *
        quarterPowerUpper (c - ((index.val + 1 : ℕ) : ℝ)) * ((index.val + 1 : ℕ) : ℝ)) *
        |(position : ℝ) - (reference : ℝ)| * X ^ (c - 1) / target := by
      apply div_le_div_of_nonneg_right _ htarget.le
      exact mul_le_mul_of_nonneg_left hpower
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (quarterPowerUpper_pos _).le) (Nat.cast_nonneg _)) (abs_nonneg _))
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconstant (abs_nonneg _))
        (Real.rpow_nonneg hXpos.le _)) htarget.le

/-- Paper: b:sp-base, b:sp-pbox. The true h=1 coefficient supplies
the actual maximum lower bound, retaining the exact position gap and T. -/
theorem originalRetainedPowerAmplitude_lower {c scale : ℝ} (hc : 0 < c) (hscale : 0 < scale)
    (cutoff : ℕ) (hcutoff : 0 < cutoff) {X Y multiplier target : ℝ}
    (position reference : ℕ) (hX : 0 < X) (hY : 0 < Y)
    (hmultiplier : 0 < multiplier) (htarget : 0 < target)
    (hellLow : (1 / 4 : ℝ) ≤ normalizedPowerMultiplier X Y multiplier)
    (hellHigh : normalizedPowerMultiplier X Y multiplier ≤ 4) :
    scale * c * quarterPowerLower (c - 1) *
        |(position : ℝ) - (reference : ℝ)| * X ^ (c - 1) / target ≤
      finitePowerAmplitude hcutoff
        (originalRetainedPowerAmplitude c scale cutoff Y multiplier target position reference) := by
  let first : Fin cutoff := ⟨0, hcutoff⟩
  have hbinomial : powerBinomial c 1 = c := by
    simp [powerBinomial, fallingCoefficient]
  have hell := normalizedPowerMultiplier_pos hX hY hmultiplier
  have hfirst := abs_le_finitePowerAmplitude hcutoff
    (originalRetainedPowerAmplitude c scale cutoff Y multiplier target position reference) first
  rw [originalRetainedPowerAmplitude_normalized c scale cutoff position reference hX hY hmultiplier first] at hfirst
  simp only [first, Nat.zero_add, Nat.cast_one, pow_one, hbinomial, abs_mul, abs_div,
    abs_of_pos hscale, abs_of_pos hc, abs_of_pos htarget,
    abs_of_nonneg (Real.rpow_nonneg hell.le _), abs_of_nonneg (Real.rpow_nonneg hX.le _)] at hfirst
  apply le_trans _ hfirst
  have hlower := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_quarter_box hellLow hellHigh (c - 1)).1
        (mul_nonneg hscale.le hc.le)) (abs_nonneg ((position : ℝ) - (reference : ℝ))))
    (Real.rpow_nonneg hX.le (c - 1))
  have hh := div_le_div_of_nonneg_right hlower htarget.le
  convert hh using 1
  ring

end GelfondSarnak.PowerTransfer
