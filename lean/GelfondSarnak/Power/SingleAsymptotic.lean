import GelfondSarnak.Power.HigherBudgets

/-! # The uniform asymptotic single-power exponential estimate -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open Filter

/-- Paper: b:power-phase-single. The actual highest derivative is eventually below one half after
all permitted draw steps, uniformly over the entire amplitude band. -/
theorem eventual_single_multiplier_budget {c : ℝ} (hc : 1 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ amplitude : ℝ, |amplitude| ≤ X ^ (1 / 5 : ℝ) →
      (⌊X ^ singleStepExponent c⌋₊ : ℝ) ^ singleDifferenceCount c *
        (|amplitude| * powerDerivativeUpper c (singleDifferenceCount c + 1) *
          X ^ (c - (singleDifferenceCount c + 1 : ℕ))) ≤ 1 / 2 := by
  let n := singleDifferenceCount c
  let h := singleStepExponent c
  let C := powerDerivativeUpper c (n + 1)
  have hC : 0 ≤ C := powerDerivativeUpper_nonneg _ _
  have hid := (single_exponent_identities hc).1
  have hexp : h * (n : ℝ) + 1 / 5 + (c - (n + 1 : ℕ)) = -(3 / 10 : ℝ) := by
    dsimp only [n, h]
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_const_mul_rpow_le (2 * C) (by norm_num : -(3 / 10 : ℝ) < 0)]
      with X hX hbound
  intro amplitude hamp
  have hXpos := zero_lt_one.trans_le hX
  have hfloor : (⌊X ^ h⌋₊ : ℝ) ≤ X ^ h := Nat.floor_le (Real.rpow_nonneg hXpos.le _)
  have hprod := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor n)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hamp hC) (Real.rpow_nonneg hXpos.le _))
    (by positivity : 0 ≤ |amplitude| * C * X ^ (c - (n + 1 : ℕ)))
    (pow_nonneg (Real.rpow_nonneg hXpos.le h) n)
  have heq : (X ^ h) ^ n * (X ^ (1 / 5 : ℝ) * C * X ^ (c - (n + 1 : ℕ))) =
      C * X ^ (-(3 / 10 : ℝ)) := by
    calc
      _ = C * ((X ^ h) ^ n * X ^ (1 / 5 : ℝ) * X ^ (c - (n + 1 : ℕ))) := by ring
      _ = _ := by
        rw [Parameters.rpow_nat_power hXpos.le, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos, hexp]
  rw [heq] at hprod
  rw [Real.rpow_zero] at hbound
  change (⌊X ^ h⌋₊ : ℝ) ^ n * (|amplitude| * C * X ^ (c - (n + 1 : ℕ))) ≤ _
  nlinarith only [hprod, hbound]

/-- Paper: b:power-phase-single. Every fixed shift and every differencing endpoint strip fit inside
the original positive multiplicative box. -/
theorem eventual_single_domain_budget {c : ℝ} (hc : 1 < c) (shift : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      (singleDifferenceCount c : ℝ) * (⌊X ^ singleStepExponent c⌋₊ : ℝ) + |shift| ≤ X / 2 := by
  have hh : singleStepExponent c < 1 := by linarith [(singleStepExponent_bounds hc).2]
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 * |shift|),
    Parameters.eventually_const_mul_rpow_le (4 * (singleDifferenceCount c : ℝ)) hh]
      with X hX hshift hstep
  rw [Real.rpow_one] at hstep
  have hfloor : (⌊X ^ singleStepExponent c⌋₊ : ℝ) ≤ X ^ singleStepExponent c :=
    Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hX) _)
  have hmul := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg (singleDifferenceCount c))
  nlinarith

/-- Paper: b:power-phase-single. The full finite error is eventually below the stated power saving,
with a threshold preceding every amplitude and interval choice. -/
theorem eventual_single_error {c : ℝ} (hc : 1 < c)
    (hnoninteger : c ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ∀ᶠ X : ℝ in atTop, ∀ (L : ℕ) (amplitude : ℝ),
      X ^ (1 - singleSaving c) ≤ L → X ^ (-(1 / 5 : ℝ)) ≤ |amplitude| →
      (singleDifferenceCount c : ℝ) *
          ((2 * X ^ (singleStepExponent c - singleSmallExponent c) + 1) /
            (⌊X ^ singleStepExponent c⌋₊ : ℝ)) + vdError (singleDifferenceCount c) ⌊X ^ singleStepExponent c⌋₊ L +
        1 / ((L : ℝ) * ((X ^ (singleStepExponent c - singleSmallExponent c)) ^ singleDifferenceCount c *
          (|amplitude| * powerDerivativeLower c (singleDifferenceCount c + 1) *
            X ^ (c - (singleDifferenceCount c + 1 : ℕ))))) ≤
          (X ^ (-singleSaving c)) ^ (2 ^ singleDifferenceCount c) := by
  obtain ⟨hh, heps, hdelta, hd1, heh, hfirst, hsecond, hthird, hfourth⟩ := single_exponent_margins hc
  have hid := single_exponent_identities hc
  apply eventual_higher_derivative_error (singleDifferenceCount c) hh
    (powerDerivativeLower_pos hnoninteger _) hfirst hsecond
  · linarith
  · nlinarith only [hid.1, hid.2.1, hfourth]

/-- Paper: b:power-phase-single. Long subintervals have the prescribed uniform mean saving for the
actual shifted power. -/
theorem eventual_single_long_interval {c : ℝ} (hc : 1 < c)
    (hnoninteger : c ∉ Set.range (Int.cast : ℤ → ℝ)) (shift : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (amplitude : ℝ) (A : ℤ) (L : ℕ),
      X ≤ (A : ℝ) → (A : ℝ) + L ≤ 2 * X + 1 → X ^ (1 - singleSaving c) ≤ L →
      X ^ (-(1 / 5 : ℝ)) ≤ |amplitude| → |amplitude| ≤ X ^ (1 / 5 : ℝ) →
      ‖intervalMean A L (fun y => e (amplitude * ((y : ℝ) + shift) ^ c))‖ ≤ X ^ (-singleSaving c) := by
  have hn := (singleDifferenceCount_bounds hc).1
  have hh := (single_exponent_margins hc).1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_floor_rpow_bounds hh, eventual_single_domain_budget hc shift,
    eventual_single_multiplier_budget hc, eventual_single_error hc hnoninteger]
      with X hX hB hdomain hmult herror
  intro amplitude A L hA hAL hL hampl hampu
  have hXpos := zero_lt_one.trans_le hX
  have hLpos : 0 < L := by
    have hl := (Real.rpow_pos_of_pos hXpos (1 - singleSaving c)).trans_le hL
    exact_mod_cast hl
  have hamppos : 0 < |amplitude| := (Real.rpow_pos_of_pos hXpos _).trans_le hampl
  have hleft : X / 2 ≤ (A : ℝ) - singleDifferenceCount c * (⌊X ^ singleStepExponent c⌋₊ : ℝ) + shift := by
    linarith [neg_abs_le shift]
  have hright : (A : ℝ) + L + singleDifferenceCount c * (⌊X ^ singleStepExponent c⌋₊ : ℝ) + shift ≤ 4 * X := by
    linarith [le_abs_self shift]
  have hb := interval_power_higher_derivative hnoninteger hXpos hamppos (by omega : 1 ≤ singleDifferenceCount c)
    hB.1 hLpos A (Real.rpow_pos_of_pos hXpos (singleStepExponent c - singleSmallExponent c))
    hleft hright (hmult amplitude hampu)
  have hh' := hb.trans (herror L amplitude hL hampl)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg hXpos.le _) (by positivity)).mp hh'

/-- Paper: b:power-phase-single. The original power exponential sum has a positive saving uniform in
the full moving amplitude band and in all original subintervals. -/
theorem power_phase_single_unweighted {c : ℝ} (hc : 1 < c)
    (hnoninteger : c ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ shift : ℝ, ∀ᶠ X : ℝ in atTop,
      ∀ (amplitude : ℝ) (A : ℤ) (L : ℕ), X ≤ (A : ℝ) → (A : ℝ) + L ≤ 2 * X + 1 →
        X ^ (-(1 / 5 : ℝ)) ≤ |amplitude| → |amplitude| ≤ X ^ (1 / 5 : ℝ) →
        ‖intervalSum A L (fun y => e (amplitude * ((y : ℝ) + shift) ^ c))‖ ≤ 2 * X ^ (1 - delta) := by
  refine ⟨singleSaving c, (single_exponent_margins hc).2.2.1, ?_⟩
  intro shift
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventual_single_long_interval hc hnoninteger shift]
    with X hX hlong
  intro amplitude A L hA hAL hampl hampu
  have hXpos := zero_lt_one.trans_le hX
  have hLupper : (L : ℝ) ≤ 2 * X := by linarith
  by_cases hL : X ^ (1 - singleSaving c) ≤ L
  · have hLpos : (0 : ℝ) < L := (Real.rpow_pos_of_pos hXpos _).trans_le hL
    have hm := hlong amplitude A L hA hAL hL hampl hampu
    rw [intervalMean, norm_mul, norm_inv, Complex.norm_natCast] at hm
    have hs := mul_le_mul_of_nonneg_left hm hLpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at hs
    calc
      _ ≤ (L : ℝ) * X ^ (-singleSaving c) := hs
      _ ≤ (2 * X) * X ^ (-singleSaving c) :=
        mul_le_mul_of_nonneg_right hLupper (Real.rpow_nonneg hXpos.le _)
      _ = 2 * X ^ (1 - singleSaving c) := by
        rw [mul_assoc]
        congr 1
        calc
          X * X ^ (-singleSaving c) = X ^ (1 : ℝ) * X ^ (-singleSaving c) := by rw [Real.rpow_one]
          _ = X ^ (1 - singleSaving c) := by rw [← Real.rpow_add hXpos]; congr 1
  · have htrivial := norm_intervalSum_le A L
      (fun y => e (amplitude * ((y : ℝ) + shift) ^ c)) (fun y => by simp)
    have hp : 0 ≤ X ^ (1 - singleSaving c) := Real.rpow_nonneg hXpos.le _
    linarith

end GelfondSarnak.PowerTransfer
