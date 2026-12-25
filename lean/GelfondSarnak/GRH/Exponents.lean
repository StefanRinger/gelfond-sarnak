import GelfondSarnak.GRH.Targets

/-! The exact exponent bookkeeping in the signed polynomial induction. -/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. The progression saving is positive. -/
theorem progressionExponent_pos : 0 < progressionExponent := by
  norm_num [progressionExponent]

/-- Paper: a:polynomial-twist. Every recursively defined saving is positive. -/
theorem polynomialExponent_pos (degree : ℕ) : 0 < polynomialExponent degree := by
  induction degree with
  | zero => exact progressionExponent_pos
  | succ degree ih =>
      exact div_pos ih (by positivity)

/-- Paper: a:polynomial-twist. The saving decreases with every degree step. -/
theorem polynomialExponent_succ_le (degree : ℕ) :
    polynomialExponent (degree + 1) ≤ polynomialExponent degree := by
  have hdegree : (1 : ℝ) ≤ ((degree + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos degree
  have hsquare : (1 : ℝ) ≤ ((degree + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hdegree
  have hpower : (1 : ℝ) ≤ (4 : ℝ) ^ (degree + 1) := one_le_pow₀ (by norm_num)
  have hdenominator : (1 : ℝ) ≤
      1024 * ((degree + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ (degree + 1) := by
    nlinarith [mul_le_mul hsquare hpower (by norm_num) (by positivity)]
  exact div_le_self (polynomialExponent_pos degree).le hdenominator

/-- Paper: a:polynomial-twist. Every saving is bounded by the initial one. -/
theorem polynomialExponent_le_progression (degree : ℕ) :
    polynomialExponent degree ≤ progressionExponent := by
  induction degree with
  | zero => exact le_rfl
  | succ degree ih => exact (polynomialExponent_succ_le degree).trans ih

/-- Paper: a:polynomial-twist. Dyadic summation always has a positive
growth exponent bounded below by one half. -/
theorem polynomialExponent_lt_half (degree : ℕ) : polynomialExponent degree < 1 / 2 := by
  have h := polynomialExponent_le_progression degree
  norm_num [progressionExponent] at h ⊢
  linarith

/-- Paper: a:polynomial-twist. The first exponent is exactly the printed
recursion, including its factor `4^1`. -/
theorem polynomialExponent_one : polynomialExponent 1 = 1 / 81920000 := by
  norm_num [polynomialExponent, progressionExponent]

/-- Paper: a:classical-prime-minor-leading. This is the printed minor-arc
exponent with `2^(2k+1)` written as `2 * 4^k`. -/
def polynomialMinorExponent (degree : ℕ) : ℝ :=
  1 / (32 * (degree : ℝ) ^ 2 * (4 : ℝ) ^ degree)

/-- Paper: a:classical-prime-minor-leading. The two displayed forms of
the minor-arc exponent agree exactly. -/
theorem polynomialMinorExponent_eq (degree : ℕ) :
    polynomialMinorExponent degree =
      1 / (16 * (degree : ℝ) ^ 2 * (2 : ℝ) ^ (2 * degree + 1)) := by
  have hp : (2 : ℝ) ^ (2 * degree + 1) = 2 * (4 : ℝ) ^ degree := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [hp, polynomialMinorExponent]
  congr 1
  ring

/-- Paper: a:polynomial-twist. The minor-arc power has a factor eight
of room before absorbing its fixed logarithmic loss. -/
theorem polynomialExponent_minor_budget (degree : ℕ) :
    (polynomialExponent degree / 4) * polynomialMinorExponent (degree + 1) =
      8 * polynomialExponent (degree + 1) := by
  change (polynomialExponent degree / 4) *
      (1 / (32 * ((degree + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ (degree + 1))) =
    8 * (polynomialExponent degree /
      (1024 * ((degree + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ (degree + 1)))
  ring

/-- Paper: a:polynomial-twist. The two major-arc costs `R` consume
exactly one half of the preceding power saving. -/
theorem polynomialExponent_major_identity (epsilon : ℝ) :
    1 - epsilon + epsilon / 4 + epsilon / 4 = 1 - epsilon / 2 := by ring

/-- Paper: a:grh-progression. The Mellin line, one hundred integrations,
and the modulus growth give the claimed pre-unsmoothing power. -/
theorem progression_mellin_exponent :
    (3 / 4 : ℝ) + 100 / 4000 + 60 * progressionExponent = 389 / 500 := by
  norm_num [progressionExponent]

/-- Paper: a:grh-progression. Even after summing at most `R` unit
classes in the nonunit Mobius reduction, a positive logarithmic margin
remains before the final exponent `1 - gamma`. -/
theorem progression_nonunit_margin :
    (1 - 1 / 4000 : ℝ) + progressionExponent + 3 / 20000 =
      1 - progressionExponent := by
  norm_num [progressionExponent]

end

end GelfondSarnak.GRH
