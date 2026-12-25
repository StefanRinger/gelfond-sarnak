module

public import GelfondSarnak.Transfer.PolynomialRows.LowerForm.Algebra

@[expose] public section

/-! Congruent local arguments give bounded integer coefficients in the lower linear form. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Congruent integer arguments give a genuine integer quotient of every
power difference, with a bound uniform over the chosen modulus. -/
theorem integer_power_difference_quotient {R : ℕ} (hR : 1 ≤ R) {x z : ℤ}
    (hcongruent : Int.ModEq (R : ℤ) z x) (j degree : ℕ) (hj : j ≤ degree)
    {V : ℝ} (hV : 1 ≤ V) (hx : |(x : ℝ)| ≤ V) (hz : |(z : ℝ)| ≤ V) :
    ∃ q : ℤ, (z : ℝ) ^ j - (x : ℝ) ^ j = (R : ℝ) * q ∧ |(q : ℝ)| ≤ 2 * V ^ degree := by
  have hdiv : (R : ℤ) ∣ z ^ j - x ^ j := Int.modEq_iff_dvd.mp (hcongruent.symm.pow j)
  obtain ⟨q, hq⟩ := hdiv
  have hreal : (z : ℝ) ^ j - (x : ℝ) ^ j = (R : ℝ) * q := by exact_mod_cast hq
  refine ⟨q, hreal, ?_⟩
  have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hzpow : |(z : ℝ) ^ j| ≤ V ^ degree := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hz _).trans (pow_le_pow_right₀ hV hj)
  have hxpow : |(x : ℝ) ^ j| ≤ V ^ degree := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ hV hj)
  calc
    |(q : ℝ)| ≤ (R : ℝ) * |(q : ℝ)| := by nlinarith [abs_nonneg (q : ℝ)]
    _ = |(z : ℝ) ^ j - (x : ℝ) ^ j| := by rw [hreal, abs_mul, abs_of_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    _ ≤ |(z : ℝ) ^ j| + |(x : ℝ) ^ j| := by simpa using abs_sub_le ((z : ℝ) ^ j) 0 ((x : ℝ) ^ j)
    _ ≤ _ := by linarith

/-- The exact arithmetic relation between the local moduli clears the
linear power-difference quotient without any conditional distribution. -/
theorem cleared_power_difference {linear d M R : ℕ} (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hrelation : linear * M = R * d) {x z : ℤ} (hcongruent : Int.ModEq (R : ℤ) z x)
    (j degree : ℕ) (hj : j ≤ degree) {V : ℝ} (hV : 1 ≤ V)
    (hx : |(x : ℝ)| ≤ V) (hz : |(z : ℝ)| ≤ V) :
    ∃ q : ℤ, (d : ℝ) * ((z : ℝ) ^ j - (x : ℝ) ^ j) / M = (linear : ℝ) * q ∧
      |(q : ℝ)| ≤ 2 * V ^ degree := by
  obtain ⟨q, hq, hqBound⟩ := integer_power_difference_quotient hR hcongruent j degree hj hV hx hz
  refine ⟨q, ?_, hqBound⟩
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hrelationR : (linear : ℝ) * M = (R : ℝ) * d := by exact_mod_cast hrelation
  rw [hq]
  apply (div_eq_iff hMne).mpr
  linear_combination -(q : ℝ) * hrelationR

/-- The exact integer binomial and local-power coefficient has the common finite-degree bound. -/
theorem higher_integer_coefficient_bound {j k degree : ℕ} (hj : j ≤ degree)
    (z : ℤ) {V : ℝ} (hV : 1 ≤ V) (hz : |(z : ℝ)| ≤ V) :
    |(((j.choose k : ℤ) * z ^ (j - k) : ℤ) : ℝ)| ≤ (2 : ℝ) ^ degree * V ^ degree := by
  have hc : (j.choose k : ℝ) ≤ (2 : ℝ) ^ degree := by
    exact_mod_cast (Nat.choose_le_two_pow j k).trans (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hj)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg (j.choose k) : (0 : ℝ) ≤ j.choose k), abs_pow]
  exact mul_le_mul hc ((pow_le_pow_left₀ (abs_nonneg _) hz _).trans
    (pow_le_pow_right₀ hV ((Nat.sub_le _ _).trans hj))) (by positivity) (by positivity)

end
end GelfondSarnak.Transfer.PolynomialRows
