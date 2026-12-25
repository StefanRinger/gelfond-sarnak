module

public import GelfondSarnak.Transfer.PolynomialRows.LowerForm.Remainder

@[expose] public section

/-! The exact paper parameters absorb the complete real-interval lower-form error. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The common complexity parameter dominates the original polynomial degree. -/
theorem weightC_ge_degree (degree : ℕ) : degree ≤ weightC degree := by
  have hcube : degree ≤ degree ^ 3 := Nat.le_self_pow (by omega) degree
  have hpower : 1 ≤ 2 ^ degree := Nat.one_le_pow' degree 1
  unfold weightC
  norm_num only [Nat.reducePow]
  nlinarith [Nat.mul_le_mul_left (1000000 * degree ^ 3) hpower]

/-- The exact reciprocal-radius exponent leaves a full extra power after the lower-form error. -/
theorem lower_form_parameter_margin {degree : ℕ} (hdegree : 1 ≤ degree) :
    weightC degree + 3 * degree + 14 ≤ 2 * weightH degree := by
  have hh := weightC_ge_degree degree
  unfold weightH
  omega

/-- The complete explicit real-interval error has a single exact local-scale exponent. -/
theorem lower_form_error_power {N : ℝ} (hN : 0 < N) (degree : ℕ) :
    N ^ ((weightC degree : ℝ) + 2) * ((degree : ℝ) + 1) * (3 * N) ^ degree *
      (((degree : ℝ) + 1) * (2 * degree + (2 : ℝ) ^ degree) * (2 * N ^ 2) ^ degree *
        N ^ (-2 * (weightH degree : ℝ) + 1)) =
      (((degree : ℝ) + 1) ^ 2 * (2 * degree + (2 : ℝ) ^ degree) * (6 : ℝ) ^ degree) *
        N ^ ((weightC degree : ℝ) + 3 * degree + 3 - 2 * weightH degree) := by
  have hp : (N ^ 2) ^ degree = N ^ (2 * (degree : ℝ)) := by
    rw [← Real.rpow_natCast N 2, rpow_nat_power hN.le]
    norm_num
  rw [mul_pow, mul_pow, hp, ← Real.rpow_natCast N degree]
  calc
    _ = (((degree : ℝ) + 1) ^ 2 * (2 * degree + (2 : ℝ) ^ degree) * (6 : ℝ) ^ degree) *
        (N ^ ((weightC degree : ℝ) + 2) * N ^ (degree : ℝ) * N ^ (2 * (degree : ℝ)) *
          N ^ (-2 * (weightH degree : ℝ) + 1)) := by
      rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]
      ring
    _ = _ := by
      rw [← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_add hN]
      congr 2
      ring

/-- Paper: b:sp-lowform.
The true remainder, controlled on `|t|≤3N` and all `|x|,|z|≤2N²`, is
smaller than `N^(-10)` for the paper's actual integer modulus range. -/
theorem eventually_lower_form_error_budget (degree : ℕ) (hdegree : 1 ≤ degree) :
    ∀ᶠ N : ℝ in atTop, ∀ M : ℕ,
      (M : ℝ) ≤ N ^ ((weightC degree : ℝ) + 2) →
      (M : ℝ) * ((degree : ℝ) + 1) * (3 * N) ^ degree *
        (((degree : ℝ) + 1) * (2 * degree + (2 : ℝ) ^ degree) * (2 * N ^ 2) ^ degree *
          N ^ (-2 * (weightH degree : ℝ) + 1)) ≤ N ^ (-10 : ℝ) := by
  have hmargin : (weightC degree : ℝ) + 3 * degree + 14 ≤ 2 * weightH degree := by
    exact_mod_cast lower_form_parameter_margin hdegree
  have hexp : (weightC degree : ℝ) + 3 * degree + 3 - 2 * weightH degree < -10 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le
      (((degree : ℝ) + 1) ^ 2 * (2 * degree + (2 : ℝ) ^ degree) * (6 : ℝ) ^ degree) hexp]
    with N hN hbudget
  intro M hM
  calc
    _ ≤ N ^ ((weightC degree : ℝ) + 2) * ((degree : ℝ) + 1) * (3 * N) ^ degree *
        (((degree : ℝ) + 1) * (2 * degree + (2 : ℝ) ^ degree) * (2 * N ^ 2) ^ degree *
          N ^ (-2 * (weightH degree : ℝ) + 1)) := by
      gcongr
    _ = _ := lower_form_error_power (zero_lt_one.trans_le hN) degree
    _ ≤ _ := hbudget

/-- The two original integer modulus bounds imply the lower-form modulus range. -/
theorem lower_form_modulus_bound (degree D R M : ℕ) (hrelation : M = D * R)
    {N : ℝ} (hN : 1 ≤ N) (hD : (D : ℝ) ≤ N ^ ((weightC degree : ℝ) + 1))
    (hR : (R : ℝ) ≤ N) : (M : ℝ) ≤ N ^ ((weightC degree : ℝ) + 2) := by
  rw [hrelation, Nat.cast_mul]
  calc
    _ ≤ N ^ ((weightC degree : ℝ) + 1) * N := mul_le_mul hD hR (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      conv_lhs => rhs; rw [← Real.rpow_one N]
      rw [← Real.rpow_add (zero_lt_one.trans_le hN)]
      congr 1
      ring

end
end GelfondSarnak.Transfer.PolynomialRows
