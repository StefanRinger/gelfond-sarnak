module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.WeylBudget

@[expose] public section

/-! The exact paper slack pays the Fourier indices, Weyl root and final
`Q^(-60)` discrepancy without changing the polynomial-transfer exponents. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters

/-- The paper slack absorbs the exponential degree factor with its explicit constant. -/
theorem rowOmega_degree_power_bound {degree : ℕ} (hdegree : 1 ≤ degree) :
    (degree : ℝ) * (2 : ℝ) ^ degree * rowOmega degree ≤ 1 / 100000000 := by
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hp : (2 : ℝ) ^ degree ≤ 4 ^ degree := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hbase : (degree : ℝ) * (2 : ℝ) ^ degree ≤ degree ^ 2 * 4 ^ degree :=
    mul_le_mul (by nlinarith) hp (by positivity) (by positivity)
  unfold rowOmega
  rw [mul_inv_le_iff₀ (by positivity : 0 < (10 : ℝ) ^ 8 * degree ^ 2 * 4 ^ degree)]
  norm_num
  nlinarith

/-- The positive differencing exponent is at most one. -/
theorem slope_difference_exponent_bounds {degree : ℕ} (hdegree : 1 ≤ degree) :
    0 < rowOmega degree / (2 * degree) ∧ rowOmega degree / (2 * degree) ≤ 1 := by
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have ho := rowOmega_bounds hdegree
  have hoPos : 0 < rowOmega degree := ho.1
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 2 * (degree : ℝ))).mpr
  linarith

/-- Every polynomial slope degree leaves a strict margin for all `Q^120` modes. -/
theorem slope_difference_frequency_margin {degree k : ℕ} (hdegree : 1 ≤ degree)
    (hk : k ≤ degree) :
    rowOmega degree / (2 * degree) * ((k - 1 : ℕ) : ℝ) + 120 * rowOmega degree ^ 4 <
      rowOmega degree := by
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have ho := (rowOmega_bounds hdegree).1
  have hone := (rowOmega_bounds hdegree).2
  have hsmall := rowOmega_le_small hdegree
  have hkReal : ((k - 1 : ℕ) : ℝ) ≤ degree := by exact_mod_cast (Nat.sub_le k 1).trans hk
  have hfirst := mul_le_mul_of_nonneg_left hkReal
    (show 0 ≤ rowOmega degree / (2 * degree) by positivity)
  have hcancel : rowOmega degree / (2 * degree) * (degree : ℝ) = rowOmega degree / 2 := by
    field_simp
  rw [hcancel] at hfirst
  have hpow : rowOmega degree ^ 4 ≤ rowOmega degree ^ 2 := by
    have hh := pow_le_one₀ ho.le hone (n := 2)
    nlinarith [sq_nonneg (rowOmega degree)]
  have hsquare : rowOmega degree ^ 2 ≤ rowOmega degree / 1000 := by
    nlinarith [mul_le_mul_of_nonneg_left hsmall ho.le]
  linarith

/-- The common positive Fourier saving of all positive polynomial-slope degrees. -/
def slopeFourierExponent (degree : ℕ) : ℝ :=
  rowOmega degree / ((degree : ℝ) * (2 : ℝ) ^ (degree - 1))

/-- The common saving is positive. -/
theorem slopeFourierExponent_pos {degree : ℕ} (hdegree : 1 ≤ degree) :
    0 < slopeFourierExponent degree := by
  have hd : (0 : ℝ) < degree := by exact_mod_cast hdegree
  have ho := (rowOmega_bounds hdegree).1
  unfold slopeFourierExponent
  positivity

/-- The full Weyl root is at least the announced common saving, including
the two distinct positive degrees occurring in the cancellation case. -/
theorem slopeFourierExponent_le_root {degree k : ℕ} (hdegree : 1 ≤ degree)
    (hk : 1 ≤ k) (hks : k < degree) :
    slopeFourierExponent degree ≤
      (rowOmega degree / (2 * degree)) / ((2 ^ (k - 1) : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < degree := by exact_mod_cast hdegree
  have ho := (rowOmega_bounds hdegree).1
  have hp : (2 : ℝ) ^ k ≤ 2 ^ (degree - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have heq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    calc
      _ = (2 : ℝ) ^ ((k - 1) + 1) := by congr 1; omega
      _ = _ := by rw [pow_succ]; ring
  have hden : 2 * (degree : ℝ) * (2 : ℝ) ^ (k - 1) ≤ (degree : ℝ) * (2 : ℝ) ^ (degree - 1) := by
    rw [heq] at hp
    nlinarith [mul_le_mul_of_nonneg_left hp hd.le]
  unfold slopeFourierExponent
  rw [div_div]
  push_cast
  exact div_le_div_of_nonneg_left ho.le (by positivity) hden

/-- Paper: b:sp-pol, distribution of slopes.
The exact slack leaves the full margin `180ω⁴ < ω/(s 2^(s-1))`. -/
theorem slopeFourierExponent_margin {degree : ℕ} (hdegree : 1 ≤ degree) :
    180 * rowOmega degree ^ 4 < slopeFourierExponent degree := by
  have hd : (0 : ℝ) < degree := by exact_mod_cast hdegree
  have ho := (rowOmega_bounds hdegree).1
  have hone := (rowOmega_bounds hdegree).2
  have hpower := rowOmega_degree_power_bound hdegree
  have hp : (2 : ℝ) ^ (degree - 1) ≤ 2 ^ degree :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le degree 1)
  have hbase : (degree : ℝ) * (2 : ℝ) ^ (degree - 1) * rowOmega degree ≤ 1 / 100000000 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hd.le) ho.le).trans hpower
  have hpow3 : rowOmega degree ^ 3 ≤ rowOmega degree :=
    rowOmega_cube_le hdegree
  have hh := mul_le_mul_of_nonneg_left hpow3
    (show 0 ≤ (degree : ℝ) * (2 : ℝ) ^ (degree - 1) by positivity)
  have hsmall : 180 * ((degree : ℝ) * (2 : ℝ) ^ (degree - 1) * rowOmega degree ^ 3) < 1 := by
    linarith
  unfold slopeFourierExponent
  apply (lt_div_iff₀ (by positivity : 0 < (degree : ℝ) * (2 : ℝ) ^ (degree - 1))).mpr
  have hh' := mul_lt_mul_of_pos_right hsmall ho
  nlinarith

end
end GelfondSarnak.Transfer.PolynomialRows
