import GelfondSarnak.Power.HigherBudgets

/-! # Two fixed drawing budgets for the large-amplitude derivative range -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-analytic. The common saving is fixed by the maximum
derivative order, before the actual order, phase, amplitude and interval. -/
def largeDerivativeKappa (r : ℕ) : ℝ :=
  1 / (1000 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ))

/-- Paper: b:sp-analytic. The two derivative-size sectors have
lower exponents one quarter and three quarters. -/
def largeDerivativeAlphaLower (high : Bool) : ℝ := if high then 3 / 4 else 1 / 4

/-- Paper: b:sp-analytic. Fixed upper endpoints cover the entire
derivative-size range, including the harmless closed upper endpoint. -/
def largeDerivativeAlphaUpper (high : Bool) : ℝ := if high then 5 / 4 else 3 / 4

/-- Paper: b:sp-analytic. The actual draw scale is the floor of
the corresponding real power with exponent one or five over eight n. -/
def largeDerivativeStepExponent (n : ℕ) (high : Bool) : ℝ :=
  if high then 5 / (8 * (n : ℝ)) else 1 / (8 * (n : ℝ))

/-- Paper: b:sp-analytic. A fixed small-step reserve preserves
the full derivative product while making exceptional draws negligible. -/
def largeDerivativeSmallExponent (n : ℕ) : ℝ := 1 / (100 * (n : ℝ))

/-- Paper: b:sp-analytic. Both sectors give the same exact
upper-multiplier and lower-first-derivative exponent budgets. -/
theorem largeDerivative_exponent_identities {n : ℕ} (hn : 1 ≤ n) (high : Bool) :
    largeDerivativeStepExponent n high * (n : ℝ) -
        largeDerivativeAlphaLower high = -(1 / 8 : ℝ) ∧
      (99 / 100 : ℝ) +
          (largeDerivativeStepExponent n high - largeDerivativeSmallExponent n) * n -
          1 / 5 - largeDerivativeAlphaUpper high - 1 / 100 = 29 / 200 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  cases high <;>
    simp only [largeDerivativeStepExponent, largeDerivativeSmallExponent,
      largeDerivativeAlphaLower, largeDerivativeAlphaUpper, Bool.false_eq_true,
      ite_false, ite_true] <;>
    constructor <;> field_simp [hn0] <;> ring

/-- Paper: b:sp-analytic. Every fixed drawing scale is positive
and at most the power five eighths; the small-step reserve is at most one percent. -/
theorem largeDerivative_step_bounds {n : ℕ} (hn : 1 ≤ n) (high : Bool) :
    0 < largeDerivativeStepExponent n high ∧
      largeDerivativeStepExponent n high ≤ 5 / 8 ∧
      0 < largeDerivativeSmallExponent n ∧
      largeDerivativeSmallExponent n ≤ 1 / 100 ∧
      largeDerivativeSmallExponent n < largeDerivativeStepExponent n high := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have heps : 0 < largeDerivativeSmallExponent n := by
    unfold largeDerivativeSmallExponent
    positivity
  have hepsup : largeDerivativeSmallExponent n ≤ 1 / 100 := by
    unfold largeDerivativeSmallExponent
    apply (div_le_iff₀ (by positivity : 0 < 100 * (n : ℝ))).mpr
    nlinarith
  cases high <;>
    simp only [largeDerivativeStepExponent, Bool.false_eq_true, ite_false, ite_true]
  all_goals
    refine ⟨by positivity, ?_, heps, hepsup, ?_⟩
  all_goals first
    | (apply (div_le_iff₀ (by positivity : 0 < 8 * (n : ℝ))).mpr; nlinarith)
    | (unfold largeDerivativeSmallExponent
       apply (div_lt_div_iff₀ (by positivity : 0 < 100 * (n : ℝ))
         (by positivity : 0 < 8 * (n : ℝ))).mpr
       nlinarith)

/-- Paper: b:sp-analytic. The common saving stays below one tenth
of the small-step reserve after taking the exact van der Corput power. -/
theorem largeDerivative_kappa_power_bound {r n : ℕ} (hn : 1 ≤ n) (hnr : n ≤ r) :
    0 < largeDerivativeKappa r ∧
      largeDerivativeKappa r * ((2 ^ n : ℕ) : ℝ) ≤
        largeDerivativeSmallExponent n / 10 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hnr' : (n : ℝ) ≤ r := by exact_mod_cast hnr
  have hpowr : (((2 ^ r : ℕ) : ℝ)) ≠ 0 := by positivity
  have hk : 0 < largeDerivativeKappa r := by
    unfold largeDerivativeKappa
    positivity
  have hpow : ((2 ^ n : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
    exact_mod_cast pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hnr
  refine ⟨hk, ?_⟩
  calc
    largeDerivativeKappa r * ((2 ^ n : ℕ) : ℝ) ≤
        largeDerivativeKappa r * ((2 ^ r : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hpow hk.le
    _ = 1 / (1000 * (r : ℝ)) := by
      unfold largeDerivativeKappa
      field_simp [hr0.ne', hpowr]
      <;> ring
    _ ≤ 1 / (1000 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hnr' (by norm_num))
    _ = largeDerivativeSmallExponent n / 10 := by
      unfold largeDerivativeSmallExponent
      ring

/-- Paper: b:sp-analytic. All four original higher-derivative
error exponents have strict positive margins in both fixed sectors. -/
theorem largeDerivative_exponent_margins {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n ≤ r) (high : Bool) :
    0 < largeDerivativeStepExponent n high ∧
      0 < largeDerivativeKappa r ∧ largeDerivativeKappa r ≤ 1 / 1000 ∧
      largeDerivativeKappa r * ((2 ^ n : ℕ) : ℝ) < largeDerivativeSmallExponent n ∧
      largeDerivativeKappa r * ((2 ^ n : ℕ) : ℝ) < largeDerivativeStepExponent n high ∧
      largeDerivativeKappa r * ((2 ^ n : ℕ) : ℝ) <
        99 / 100 - largeDerivativeStepExponent n high ∧
      largeDerivativeKappa r * ((2 ^ n : ℕ) : ℝ) <
        99 / 100 +
          (largeDerivativeStepExponent n high - largeDerivativeSmallExponent n) * n -
          1 / 5 + (-largeDerivativeAlphaUpper high - 1 / 100) := by
  obtain ⟨hh, hhup, heps, hepsup, hepsh⟩ := largeDerivative_step_bounds hn high
  obtain ⟨hk, hbudget⟩ := largeDerivative_kappa_power_bound hn hnr
  have hpow : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2) (n := n)
  have hkpower : largeDerivativeKappa r ≤
      largeDerivativeKappa r * ((2 ^ n : ℕ) : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hk.le
  have hlast := (largeDerivative_exponent_identities hn high).2
  refine ⟨hh, hk, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Paper: b:sp-analytic. The actual strict order bound leaves
the full ten-kappa saving required before the Fourier cutoff. -/
theorem largeDerivative_tenKappa_margins {r n : ℕ}
    (hn : 1 ≤ n) (hnr : n + 1 ≤ r) (high : Bool) :
    0 < 10 * largeDerivativeKappa r ∧ 10 * largeDerivativeKappa r ≤ 1 / 100 ∧
      (10 * largeDerivativeKappa r) * ((2 ^ n : ℕ) : ℝ) < largeDerivativeSmallExponent n ∧
      (10 * largeDerivativeKappa r) * ((2 ^ n : ℕ) : ℝ) < largeDerivativeStepExponent n high ∧
      (10 * largeDerivativeKappa r) * ((2 ^ n : ℕ) : ℝ) <
        99 / 100 - largeDerivativeStepExponent n high ∧
      (10 * largeDerivativeKappa r) * ((2 ^ n : ℕ) : ℝ) <
        99 / 100 +
          (largeDerivativeStepExponent n high - largeDerivativeSmallExponent n) * n -
          1 / 5 + (-largeDerivativeAlphaUpper high - 1 / 100) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hnr' : (n : ℝ) ≤ r := by exact_mod_cast (show n ≤ r by omega)
  have hpowr : (((2 ^ r : ℕ) : ℝ)) ≠ 0 := by positivity
  obtain ⟨hh, hhup, heps, hepsup, hepsh⟩ := largeDerivative_step_bounds hn high
  have hm := largeDerivative_exponent_margins hn (by omega : n ≤ r) high
  have hk := hm.2.1
  have hpow : 2 * ((2 ^ n : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * 2 ^ n ≤ (2 : ℕ) ^ r by
      simpa only [pow_succ, Nat.mul_comm] using
        pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hnr)
  have hbudget : (10 * largeDerivativeKappa r) * ((2 ^ n : ℕ) : ℝ) ≤
      largeDerivativeSmallExponent n / 2 := by
    calc
      _ = 5 * (largeDerivativeKappa r * (2 * ((2 ^ n : ℕ) : ℝ))) := by ring
      _ ≤ 5 * (largeDerivativeKappa r * ((2 ^ r : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hk.le) (by norm_num)
      _ = 1 / (200 * (r : ℝ)) := by
        unfold largeDerivativeKappa
        field_simp [hr0.ne', hpowr]
        <;> ring
      _ ≤ 1 / (200 * (n : ℝ)) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hnr' (by norm_num))
      _ = largeDerivativeSmallExponent n / 2 := by
        unfold largeDerivativeSmallExponent
        ring
  have hlast := (largeDerivative_exponent_identities hn high).2
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hm.2.2.1]

end GelfondSarnak.PowerTransfer
