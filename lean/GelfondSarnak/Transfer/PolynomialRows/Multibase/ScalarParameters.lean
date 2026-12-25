module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.ScalarBudgets
public import GelfondSarnak.Geometry.ModulusSize

@[expose] public section

/-! The smaller multibase scalar coefficient range has its own genuine
Weyl budgets. None of the single-base fixed decimal exponents are reused. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open TestGeometry

/-- The actual multibase slack is the original row slack multiplied by the separation budget. -/
theorem testOmega_eq_nu_mul_rowOmega (degree : ℕ) (lambda separation : ℝ) :
    testOmega degree lambda separation = testNu degree lambda separation * rowOmega degree := by
  simp only [testOmega, rowOmega, div_eq_mul_inv]

/-- Every scalar degree has a uniform strict power reserve relative to the actual multibase alpha.
-/
theorem multibaseOmega_degree_power_bound {degree k : ℕ} (hdegree : 2 ≤ degree)
    (hk : k ≤ degree) {lambda separation : ℝ} (hlambda : 0 < lambda) (hsep : 0 < separation) :
    (k : ℝ) * (2 : ℝ) ^ (k - 1) * testOmega degree lambda separation ≤
      testAlpha degree lambda / 10000000000 := by
  have hnu := testNu_bounds hdegree hlambda hsep
  have hrow := rowOmega_smaller_degree_power_bound (by omega : 1 ≤ degree) hk
  rw [testOmega_eq_nu_mul_rowOmega]
  calc
    _ = ((k : ℝ) * (2 : ℝ) ^ (k - 1) * rowOmega degree) * testNu degree lambda separation := by ring
    _ ≤ (1 / 100000000 : ℝ) * testNu degree lambda separation :=
      mul_le_mul_of_nonneg_right hrow hnu.1.le
    _ ≤ (1 / 100000000 : ℝ) * (testAlpha degree lambda / 100) :=
      mul_le_mul_of_nonneg_left hnu.2.1 (by norm_num)
    _ = _ := by ring

/-- Auxiliary Weyl-difference exponent matching the actual coefficient bound `N^(-2 alpha)`. -/
def multibaseScalarRho (k : ℕ) (alpha : ℝ) : ℝ := 4 * alpha / k

/-- The actual multibase auxiliary exponent reproduces the required scalar upper coefficient
exactly. -/
theorem multibaseScalarRho_identity {k : ℕ} (hk : 1 ≤ k) (alpha : ℝ) :
    (k : ℝ) * multibaseScalarRho k alpha / 2 = 2 * alpha := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold multibaseScalarRho
  field_simp
  ring

/-- Paper: b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar.
The true smaller multibase slack pays every scalar Weyl and Fejer margin,
uniformly for all possible positive scalar degrees. -/
theorem multibase_scalar_count_margins {degree k : ℕ} (hdegree : 2 ≤ degree)
    (hk : 1 ≤ k) (hks : k ≤ degree) (baseCount : ℕ)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    let alpha := testAlpha degree lambda
    let omega := testOmega degree lambda separation
    let rho := multibaseScalarRho k alpha
    let K := 5000 * modulusConstant baseCount degree
    0 < rho ∧ 0 < 10 * omega ∧ 5 * (10 * omega) ≤ 1 / 2 ∧
      20 * (10 * omega) * ((2 ^ (k - 1) : ℕ) : ℝ) < rho / 10 ∧
      20 * (10 * omega) * ((2 ^ (k - 1) : ℕ) : ℝ) < K - rho / 10 ∧
      20 * (10 * omega) * ((2 ^ (k - 1) : ℕ) : ℝ) < K - 2 * (1 / 2) ∧
      10 * (10 * omega) + ((k - 1 : ℕ) : ℝ) * rho / 10 - (k : ℝ) * rho / 2 < 0 := by
  dsimp only
  let alpha := testAlpha degree lambda
  let omega := testOmega degree lambda separation
  let rho := multibaseScalarRho k alpha
  have hkReal : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  have ha := testAlpha_bounds hdegree hlambda hlambda1
  have haSmall : alpha ≤ 1 := by
    have hr := testRho_small hdegree hlambda hlambda1
    dsimp [alpha]
    linarith
  have ho := (testOmega_bounds hdegree hlambda hlambda1 hsep).1
  have hprod := multibaseOmega_degree_power_bound hdegree hks hlambda hsep
  have hone := multibaseOmega_degree_power_bound hdegree (by omega : 1 ≤ degree) hlambda hsep
  norm_num only [Nat.reduceSub, pow_zero, Nat.cast_one, one_mul] at hone
  have hC : (1 : ℝ) ≤ modulusConstant baseCount degree := by
    have hp := degreeConstant_pos hdegree
    have ht : (0 : ℝ) ≤ baseCount := Nat.cast_nonneg _
    unfold modulusConstant
    nlinarith
  have hrho : 0 < rho := div_pos (mul_pos (by norm_num) ha.1) hkPos
  have hrhoId := multibaseScalarRho_identity hk alpha
  have hrhoSmall : rho / 10 ≤ 1 := by
    change (4 * alpha / k) / 10 ≤ 1
    rw [div_div]
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) * 10)).mpr
    linarith
  have hfirst : 20 * (10 * omega) * ((2 ^ (k - 1) : ℕ) : ℝ) < rho / 10 := by
    change 20 * (10 * omega) * ((2 ^ (k - 1) : ℕ) : ℝ) < (4 * alpha / k) / 10
    rw [div_div]
    apply (lt_div_iff₀ (by positivity : 0 < (k : ℝ) * 10)).mpr
    push_cast
    change (k : ℝ) * (2 : ℝ) ^ (k - 1) * omega ≤ alpha / 10000000000 at hprod
    have haPos : 0 < alpha := ha.1
    nlinarith
  have hmode : ((k - 1 : ℕ) : ℝ) * rho / 10 ≤ 2 * alpha / 5 := by
    have hkm : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    have hh := mul_le_mul_of_nonneg_right hkm hrho.le
    change (k : ℝ) * rho / 2 = 2 * alpha at hrhoId
    nlinarith
  change omega ≤ alpha / 10000000000 at hone
  refine ⟨hrho, by positivity, by nlinarith, hfirst, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · have haPos : 0 < alpha := ha.1
    change (k : ℝ) * rho / 2 = 2 * alpha at hrhoId
    nlinarith

end
end GelfondSarnak.Transfer.PolynomialRows
