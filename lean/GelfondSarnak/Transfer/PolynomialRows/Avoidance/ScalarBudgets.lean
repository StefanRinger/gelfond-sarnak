module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.ArcDistribution
public import GelfondSarnak.Geometry.UpperAsymptotic

@[expose] public section

/-! The exact scalar-test coefficient range satisfies the moderate-monomial counting theorem
with the saving of the paper. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters TestGeometry

/-- The slack is at most the reciprocal of its fixed leading factor. -/
theorem rowOmega_le_tiny {degree : ℕ} (hdegree : 1 ≤ degree) :
    rowOmega degree ≤ 1 / 100000000 := by
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hp : (1 : ℝ) ≤ 2 ^ degree := one_le_pow₀ (by norm_num)
  have ho := (rowOmega_bounds hdegree).1
  have hh : (1 : ℝ) ≤ (degree : ℝ) * (2 : ℝ) ^ degree := by nlinarith
  have hb := mul_le_mul_of_nonneg_right hh ho.le
  have hbase : rowOmega degree ≤ (degree : ℝ) * (2 : ℝ) ^ degree * rowOmega degree := by
    simpa only [one_mul] using hb
  exact hbase.trans (rowOmega_degree_power_bound hdegree)

/-- Every scalar degree has the same exponential slack budget. -/
theorem rowOmega_smaller_degree_power_bound {degree k : ℕ} (hdegree : 1 ≤ degree) (hk : k ≤ degree) :
    (k : ℝ) * (2 : ℝ) ^ (k - 1) * rowOmega degree ≤ 1 / 100000000 := by
  have hkReal : (k : ℝ) ≤ degree := by exact_mod_cast hk
  have hp : (2 : ℝ) ^ (k - 1) ≤ 2 ^ degree :=
    pow_le_pow_right₀ (by norm_num) ((Nat.sub_le k 1).trans hk)
  have h := mul_le_mul hkReal hp (by positivity) (Nat.cast_nonneg degree)
  exact (mul_le_mul_of_nonneg_right h (rowOmega_bounds hdegree).1.le).trans
    (rowOmega_degree_power_bound hdegree)

/-- A degree-dependent auxiliary exponent matching the exact upper
coefficient bound `N^(-7/100)` in the scalar test. -/
def scalarCountRho (k : ℕ) : ℝ := 7 / (50 * k)

/-- The auxiliary exponent matches the paper coefficient range exactly. -/
theorem scalarCountRho_identity {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * scalarCountRho k / 2 = 7 / 100 := by
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold scalarCountRho
  field_simp
  ring

/-- All numerical conditions for the monomial count follow from the exact paper slack and
the actual multiplier-interval lower bound. -/
theorem scalar_count_margins {degree k : ℕ} (hdegree : 1 ≤ degree)
    (hk : 1 ≤ k) (hks : k ≤ degree) :
    0 < scalarCountRho k ∧ 0 < 10 * rowOmega degree ∧
    5 * (10 * rowOmega degree) ≤ 1 / 2 ∧
    20 * (10 * rowOmega degree) * ((2 ^ (k - 1) : ℕ) : ℝ) < scalarCountRho k / 10 ∧
    20 * (10 * rowOmega degree) * ((2 ^ (k - 1) : ℕ) : ℝ) <
      5000 * (weightC degree : ℝ) - scalarCountRho k / 10 ∧
    20 * (10 * rowOmega degree) * ((2 ^ (k - 1) : ℕ) : ℝ) <
      5000 * (weightC degree : ℝ) - 2 * (1 / 2) ∧
    10 * (10 * rowOmega degree) + ((k - 1 : ℕ) : ℝ) * scalarCountRho k / 10 -
      (k : ℝ) * scalarCountRho k / 2 < 0 := by
  have hkReal : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ho := (rowOmega_bounds hdegree).1
  have htiny := rowOmega_le_tiny hdegree
  have hprod := rowOmega_smaller_degree_power_bound hdegree hks
  have hCnat : 0 < weightC degree := by unfold weightC; positivity
  have hC : (1 : ℝ) ≤ weightC degree := by exact_mod_cast hCnat
  have hrho : 0 < scalarCountRho k := by unfold scalarCountRho; positivity
  have hrhoId := scalarCountRho_identity hk
  have hrhoSmall : scalarCountRho k / 10 ≤ 1 := by
    unfold scalarCountRho
    rw [div_div]
    apply (div_le_iff₀ (by positivity : 0 < 50 * (k : ℝ) * 10)).mpr
    linarith
  have hfirst : 20 * (10 * rowOmega degree) * ((2 ^ (k - 1) : ℕ) : ℝ) < scalarCountRho k / 10 := by
    unfold scalarCountRho
    rw [div_div]
    apply (lt_div_iff₀ (by positivity : 0 < 50 * (k : ℝ) * 10)).mpr
    push_cast
    nlinarith
  have hmode : ((k - 1 : ℕ) : ℝ) * scalarCountRho k / 10 ≤ 7 / 500 := by
    have hkm : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    have h := mul_le_mul_of_nonneg_right hkm hrho.le
    nlinarith
  refine ⟨hrho, by positivity, by linarith, hfirst, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

end
end GelfondSarnak.Transfer.PolynomialRows
