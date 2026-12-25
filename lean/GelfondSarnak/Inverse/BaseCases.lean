module

public import GelfondSarnak.Inverse.Statement
public import GelfondSarnak.Inverse.Linear
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section

/-! # The constant and linear base cases of the inverse induction -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open Polynomial

/-- Paper: a:weyl-inverse. The constant case with the prescribed exponent `C_0`. -/
theorem inverseEstimate_zero : InverseEstimate 0 := by
  intro T Y eta hT hY heta hetaUpper P hP A hdense hA hnear
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hY0 : 0 < Y := (pow_pos hT0 _).trans_le hY
  have hApos : 0 < (A.card : ℝ) := (div_pos hY0 hT0).trans_le hdense
  obtain ⟨n, hn⟩ := Finset.card_pos.1 (by exact_mod_cast hApos)
  have he : P.eval (n : ℝ) = P.coeff 0 := by rw [eq_C_of_natDegree_le_zero hP, eval_C]; simp
  have hh := hnear n hn
  rw [he] at hh
  have hbudget : 1 ≤ T ^ inverseExponent 0 := one_le_pow₀ hT1
  refine ⟨1, by omega, by simpa using hbudget, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  simp only [Nat.cast_one, one_mul, pow_zero, div_one]
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hbudget heta])

/-- Paper: a:weyl-inverse. The linear case with the prescribed exponent `C_1`. -/
theorem inverseEstimate_one : InverseEstimate 1 := by
  intro T Y eta hT hY heta hetaUpper P hP A hdense hA hnear
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hY0 : 0 < Y := (pow_pos hT0 _).trans_le hY
  have hpow : T ^ 10 ≤ T ^ inverseExponent 1 :=
    pow_le_pow_right₀ hT1 (by norm_num [inverseExponent])
  have heta10 : eta ≤ (T ^ 10)⁻¹ := hetaUpper.trans (inv_anti₀ (pow_pos hT0 10) hpow)
  have hlin (n : ℤ) : P.eval (n : ℝ) = P.coeff 1 * n + P.coeff 0 := by
    have he := congrArg (fun R : ℝ[X] => R.eval (n : ℝ)) (eq_X_add_C_of_natDegree_le_one hP)
    simpa only [eval_add, eval_mul, eval_C, eval_X] using he
  obtain ⟨q, hq1, hq, hqslope, hqconst⟩ := linear_inverse_budget A T Y eta (P.coeff 1) (P.coeff 0)
    hT (hpow.trans hY) heta heta10 hdense hA (by intro n hn; rw [← hlin]; exact hnear n hn)
  refine ⟨q, hq1, hq.trans hpow, ?_⟩
  intro i hi
  have hbudget := mul_le_mul_of_nonneg_left hpow heta
  interval_cases i
  · simpa only [pow_zero, div_one] using hqconst.trans hbudget
  · simpa only [pow_one] using hqslope.trans (div_le_div_of_nonneg_right hbudget hY0.le)

end GelfondSarnak
