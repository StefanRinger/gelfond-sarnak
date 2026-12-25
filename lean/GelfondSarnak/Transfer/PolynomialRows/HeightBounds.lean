module

public import GelfondSarnak.Transfer.PolynomialRows.ConstraintCoordinates
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! The selected denominator and all genuine normalized derivative coefficients fit the paper
heights. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The exact paper slack pays the degree factor with a large fixed margin. -/
theorem rowOmega_degree_margin {degree : ℕ} (hdegree : 1 ≤ degree) :
    ((degree : ℝ) + 2) * rowOmega degree ≤ 1 / 1000 := by
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hp : (1 : ℝ) ≤ 4 ^ degree := one_le_pow₀ (by norm_num)
  have hbase : 1000 * ((degree : ℝ) + 2) ≤ (10 : ℝ) ^ 8 * degree ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (10 : ℝ) ^ 8 * degree ^ 2)
  have hden : 1000 * ((degree : ℝ) + 2) ≤ (10 : ℝ) ^ 8 * degree ^ 2 * 4 ^ degree := by
    nlinarith
  have hh := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1000 * ((degree : ℝ) + 2)) hden
  have hh' : rowOmega degree ≤ 1 / (1000 * ((degree : ℝ) + 2)) := by
    simpa only [rowOmega, one_div] using hh
  have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * ((degree : ℝ) + 2))).mp hh'
  nlinarith

/-- The paper slack is uniformly below one thousandth. -/
theorem rowOmega_le_small {degree : ℕ} (hdegree : 1 ≤ degree) : rowOmega degree ≤ 1 / 1000 := by
  have hh := rowOmega_degree_margin hdegree
  have hp := (rowOmega_bounds hdegree).1
  have hd : (0 : ℝ) ≤ degree := Nat.cast_nonneg _
  nlinarith

/-- Enlarging the common denominator through degree plus two fits `N^(omega^3)`. -/
theorem rowOmega_power_margin {degree : ℕ} (hdegree : 1 ≤ degree) :
    rowOmega degree ^ 4 * ((degree : ℝ) + 2) ≤ rowOmega degree ^ 3 := by
  have hh := rowOmega_degree_margin hdegree
  have homega := (rowOmega_bounds hdegree).1
  have hp : 0 ≤ rowOmega degree ^ 3 := by positivity
  have hm := mul_le_mul_of_nonneg_left hh hp
  nlinarith

/-- Cubing the paper slack can only decrease it. -/
theorem rowOmega_cube_le {degree : ℕ} (hdegree : 1 ≤ degree) : rowOmega degree ^ 3 ≤ rowOmega degree := by
  obtain ⟨ho, hone⟩ := rowOmega_bounds hdegree
  have hp : rowOmega degree ^ 2 ≤ 1 := pow_le_one₀ ho.le hone
  nlinarith [mul_le_mul_of_nonneg_left hp ho.le]

/-- Paper: b:sp-avoid.
The actual integer `b'=b₀^(s+2)` obeys the announced enlarged-denominator height. -/
theorem constraintDenominator_bound {degree denominator : ℕ} (hdegree : 1 ≤ degree)
    {N : ℝ} (hN : 1 ≤ N) (hdenominator : (denominator : ℝ) ≤ N ^ (rowOmega degree ^ 4)) :
    (constraintDenominator degree denominator : ℝ) ≤ N ^ (rowOmega degree ^ 3) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  unfold constraintDenominator
  rw [Nat.cast_pow]
  calc
    _ ≤ (N ^ (rowOmega degree ^ 4)) ^ (degree + 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) hdenominator _
    _ = N ^ (rowOmega degree ^ 4 * ((degree : ℝ) + 2)) := by rw [rpow_nat_power hNpos.le]; push_cast; rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (rowOmega_power_margin hdegree)

/-- Exact integer rescaling costs at most one height factor per degree. -/
theorem rescaledCoefficient_bound {denominator fromOrder toOrder degree : ℕ}
    {coefficient : ℤ} {H : ℝ} (hH : 1 ≤ H) (hdenominator : (denominator : ℝ) ≤ H)
    (hcoefficient : |(coefficient : ℝ)| ≤ H) (horder : toOrder ≤ degree) :
    |(rescaledCoefficient denominator fromOrder toOrder coefficient : ℝ)| ≤ H ^ (degree + 1) := by
  simp only [rescaledCoefficient, Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg denominator : (0 : ℝ) ≤ _)]
  calc
    _ ≤ H * H ^ (toOrder - (fromOrder + 1)) :=
      mul_le_mul hcoefficient (pow_le_pow_left₀ (Nat.cast_nonneg _) hdenominator _)
        (by positivity) (by linarith)
    _ ≤ H * H ^ degree := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hH ((Nat.sub_le _ _).trans horder)) (by linarith)
    _ = _ := by ring

/-- Paper: b:sp-avoid.
Every genuine binomial multiplier and integer normalized-row coefficient
fits `N^(1/10)`, uniformly in the chosen row representation. -/
theorem eventually_normalized_coefficient_bound (degree : ℕ) (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (denominator fromOrder toOrder : ℕ) (coefficient : ℤ) (c : ℕ),
      (denominator : ℝ) ≤ N ^ (rowOmega degree ^ 4) →
      |(coefficient : ℝ)| ≤ N ^ (rowOmega degree ^ 4) →
      toOrder ≤ degree → c ≤ 2 ^ degree →
      |(((c : ℤ) * rescaledCoefficient denominator fromOrder toOrder coefficient : ℤ) : ℝ)| ≤ N ^ (1 / 10 : ℝ) := by
  have homega := (rowOmega_bounds hdegree).1
  have ha : rowOmega degree ^ 4 * ((degree : ℝ) + 1) < (1 / 10 : ℝ) := by
    have hfirst : rowOmega degree ^ 4 * ((degree : ℝ) + 1) ≤ rowOmega degree ^ 4 * ((degree : ℝ) + 2) := by
      nlinarith [pow_nonneg homega.le 4]
    have hh := hfirst.trans ((rowOmega_power_margin hdegree).trans
      ((rowOmega_cube_le hdegree).trans (rowOmega_le_small hdegree)))
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_const_mul_rpow_le ((2 : ℝ) ^ degree) ha]
    with N hN hbudget
  intro denominator fromOrder toOrder coefficient c hdenominator hcoefficient horder hc
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hH : 1 ≤ N ^ (rowOmega degree ^ 4) := Real.one_le_rpow hN (by positivity)
  have hrescaled := rescaledCoefficient_bound hH hdenominator hcoefficient horder (fromOrder := fromOrder)
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
  calc
    _ ≤ ((2 : ℝ) ^ degree) * (N ^ (rowOmega degree ^ 4)) ^ (degree + 1) :=
      mul_le_mul (by exact_mod_cast hc) hrescaled (abs_nonneg _) (by positivity)
    _ = ((2 : ℝ) ^ degree) * N ^ (rowOmega degree ^ 4 * ((degree : ℝ) + 1)) := by
      rw [rpow_nat_power hNpos.le]; push_cast; rfl
    _ ≤ _ := hbudget

/-- The integer binomial coefficient in a higher original derivative is
within the uniform coefficient multiplier range. -/
theorem derivative_binomial_bound {k l degree : ℕ} (horder : k + l ≤ degree) :
    (k + l).choose l ≤ 2 ^ degree :=
  (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega : 1 ≤ 2) horder)

end
end GelfondSarnak.Transfer.PolynomialRows
