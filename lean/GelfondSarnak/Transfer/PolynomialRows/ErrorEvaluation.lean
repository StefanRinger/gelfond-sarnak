module

public import GelfondSarnak.Transfer.PolynomialRows.NormalizedRows

@[expose] public section

/-! Coefficientwise original error bounds imply uniform real-interval error bounds. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Paper: b:sp-rows, b:sp-aff.
A polynomial coefficient error scaled by the original interval length
has a uniform evaluation bound on the enlarged real interval. -/
theorem polynomial_error_eval_le (P : ℝ[X]) (degree : ℕ) {Y E c x : ℝ}
    (hdegree : P.natDegree ≤ degree) (hY : 0 < Y) (hE : 0 ≤ E) (hc : 1 ≤ c)
    (hcoeff : ∀ i ≤ degree, |P.coeff i| ≤ E / Y ^ i) (hx : |x| ≤ c * Y) :
    |P.eval x| ≤ ((degree : ℝ) + 1) * c ^ degree * E := by
  rw [eval_eq_sum_range' (show P.natDegree < degree + 1 by omega)]
  calc
    _ ≤ ∑ i ∈ Finset.range (degree + 1), |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (degree + 1), c ^ degree * E := by
      apply Finset.sum_le_sum
      intro i hi
      have hid : i ≤ degree := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul, abs_pow]
      calc
        _ ≤ (E / Y ^ i) * (c * Y) ^ i :=
          mul_le_mul (hcoeff i hid) (pow_le_pow_left₀ (abs_nonneg x) hx i)
            (by positivity) (div_nonneg hE (by positivity))
        _ = c ^ i * E := by rw [mul_pow]; field_simp
        _ ≤ c ^ degree * E := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hid) hE
    _ = _ := by simp; ring

/-- Paper: b:sp-rows.
The final selected error polynomials have the stated uniform bound on
the whole enlarged interval `[Y/2, 3Y]`. -/
theorem RepresentationControl.error_eval_le {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    {representation : RowRepresentation rows order active} {degree : ℕ} {Y H E x : ℝ}
    (control : RepresentationControl representation degree Y H E)
    (hY : 0 < Y) (hE : 0 ≤ E) (a : κ) (hx : Y / 2 ≤ x ∧ x ≤ 3 * Y) :
    |(representation.error a).eval x| ≤ ((degree : ℝ) + 1) * 3 ^ degree * E := by
  apply polynomial_error_eval_le _ degree (control.error_degree a) hY hE (by norm_num)
    (control.coefficients a)
  rw [abs_of_nonneg (by linarith : 0 ≤ x)]
  exact hx.2

/-- A positive integer denominator power cannot enlarge a normalized
polynomial error, even at arbitrary real evaluation points. -/
theorem normalized_error_eval_le (E : ℝ[X]) {denominator : ℕ}
    (hdenominator : 1 ≤ denominator) (j : ℕ) (x : ℝ) :
    |(C (((denominator : ℝ) ^ j)⁻¹) * E).eval x| ≤ |E.eval x| := by
  have hd : (1 : ℝ) ≤ denominator := by exact_mod_cast hdenominator
  have hpow : (1 : ℝ) ≤ (denominator : ℝ) ^ j := one_le_pow₀ hd
  have hinv : ((denominator : ℝ) ^ j)⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpow
  rw [eval_mul, eval_C, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((denominator : ℝ) ^ j)⁻¹)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv (abs_nonneg (E.eval x))

end
end GelfondSarnak.Transfer.PolynomialRows
