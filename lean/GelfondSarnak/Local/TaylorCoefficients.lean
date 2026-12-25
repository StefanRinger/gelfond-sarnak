module

public import GelfondSarnak.Local.AffineRemainder
public import GelfondSarnak.Parameters.FormalPolynomial
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

/-! # Exact Taylor coefficients for the local affine windows -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Polynomial Parameters

/-- Paper: `b:sp-aff`, the normalized iterated derivative is the Hasse derivative over the reals. -/
theorem dividedDerivative_eq_hasseDeriv (P : ℝ[X]) (k : ℕ) :
    dividedDerivative P k = hasseDeriv k P := by
  have hh := congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := k)) P
  simp only [LinearMap.smul_apply] at hh
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hh
  unfold dividedDerivative
  rw [← hh, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), one_smul]

/-- The literal polynomial `P(z+D*y)/M`, retaining all real coefficients. -/
def scaledTaylor (P : ℝ[X]) (z D M : ℝ) : ℝ[X] :=
  C M⁻¹ * (taylor z P).comp (C D * X)

/-- Paper: `b:sp-aff`, the scaled Taylor polynomial is exactly the original translated polynomial.
-/
theorem scaledTaylor_eval (P : ℝ[X]) (z D M y : ℝ) :
    (scaledTaylor P z D M).eval y = P.eval (z + D * y) / M := by
  simp only [scaledTaylor, eval_mul, eval_C, eval_comp, eval_X, taylor_eval]
  rw [add_comm]
  ring

/-- Paper: `b:sp-aff`, the coefficient of order `i` is exactly `D^i Phi_i(z)/M`. -/
theorem scaledTaylor_coeff (P : ℝ[X]) (z D M : ℝ) (i : ℕ) :
    (scaledTaylor P z D M).coeff i = D ^ i * (dividedDerivative P i).eval z / M := by
  simp only [scaledTaylor, coeff_C_mul, comp_C_mul_X_coeff, taylor_coeff,
    dividedDerivative_eq_hasseDeriv]
  ring

/-- Paper: `b:sp-aff`, the exact constant coefficient is `P(z)/M`. -/
theorem scaledTaylor_coeff_zero (P : ℝ[X]) (z D M : ℝ) :
    (scaledTaylor P z D M).coeff 0 = P.eval z / M := by
  simp only [scaledTaylor, coeff_C_mul, comp_C_mul_X_coeff, taylor_coeff_zero, pow_zero, mul_one]
  ring

/-- Paper: `b:sp-aff`, the exact linear coefficient is `D P'(z)/M`. -/
theorem scaledTaylor_coeff_one (P : ℝ[X]) (z D M : ℝ) :
    (scaledTaylor P z D M).coeff 1 = D * P.derivative.eval z / M := by
  simp only [scaledTaylor, coeff_C_mul, comp_C_mul_X_coeff, taylor_coeff_one, pow_one]
  ring

/-- Paper: `b:sp-aff`, scaling and translation do not increase the degree. -/
theorem scaledTaylor_natDegree (P : ℝ[X]) (z D M : ℝ) :
    (scaledTaylor P z D M).natDegree ≤ P.natDegree := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_comp_le.trans
  have hh : (C D * (X : ℝ[X])).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by simp)
  simpa only [natDegree_taylor, mul_one] using Nat.mul_le_mul_left (taylor z P).natDegree hh

/-- Paper: `b:sp-aff`, the exact higher-coefficient bounds yield an integer-valued congruence with
an untouched affine part. -/
theorem affine_form_of_taylor_bounds (P : ℝ[X]) {s : ℕ} (hs : 1 ≤ s) (hP : P.natDegree ≤ s)
    (z D M : ℝ) {delta radius : ℝ} (hdelta : 0 ≤ delta) (hradius : 1 ≤ radius)
    (hcoeff : ∀ i, 2 ≤ i → i ≤ s → circleNorm (D ^ i * (dividedDerivative P i).eval z / M) ≤ delta) :
    ∃ g : ℝ[X], g.natDegree ≤ s ∧
      (∀ y : ℤ, ∃ n : ℤ, P.eval (z + D * (y : ℝ)) / M =
        P.eval z / M + (D * P.derivative.eval z / M) * (y : ℝ) + g.eval (y : ℝ) + (n : ℝ)) ∧
      (∀ y : ℝ, |y| ≤ radius → |g.eval y| ≤ ((s : ℝ) + 1) * radius ^ s * delta) := by
  let Q := scaledTaylor P z D M
  have hQ : Q.natDegree ≤ s := (scaledTaylor_natDegree P z D M).trans hP
  refine ⟨affineRemainder s Q, (affineRemainder_degrees Q hs hQ).2, ?_, ?_⟩
  · intro y
    simpa only [Q, scaledTaylor_eval, scaledTaylor_coeff_zero, scaledTaylor_coeff_one] using
      affineRemainder_eval_integer s Q y
  · intro y hy
    apply affineRemainder_eval_le Q hs hQ hdelta hradius _ hy
    intro i hi his
    simpa only [Q, scaledTaylor_coeff] using hcoeff i hi his

end GelfondSarnak.Local
