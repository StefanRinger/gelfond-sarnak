module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # Integrating an affine factor times a complex exponential -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex

namespace GelfondSarnak.Fourier

/-- Paper: Fourier tools. The exact elementary antiderivative used
for the two affine halves of the periodic tent. -/
theorem integral_exp_mul_affine (a b : ℝ) (c A B : ℂ) (hc : c ≠ 0) :
    (∫ x in a..b, Complex.exp (c * x) * (A + B * x)) =
      Complex.exp (c * b) * ((A + B * b) / c - B / c ^ 2) -
        Complex.exp (c * a) * ((A + B * a) / c - B / c ^ 2) := by
  have hexp (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (c * y))
      (Complex.exp (c * x) * c) x := by
    exact (Complex.hasDerivAt_exp (c * x)).comp x
      (by simpa using ((hasDerivAt_id (x : ℂ)).const_mul c).comp_ofReal)
  have haffine (x : ℝ) : HasDerivAt
      (fun y : ℝ => (A + B * y) / c - B / c ^ 2) (B / c) x := by
    convert (((hasDerivAt_const x A).add
      (by simpa using ((hasDerivAt_id (x : ℂ)).const_mul B).comp_ofReal)).div_const c).sub_const
      (B / c ^ 2) using 1 <;> simp
  have hderiv (x : ℝ) : HasDerivAt
      (fun y : ℝ => Complex.exp (c * y) * ((A + B * y) / c - B / c ^ 2))
      (Complex.exp (c * x) * (A + B * x)) x := by
    convert (hexp x).mul (haffine x) using 1
    field_simp
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (by apply Continuous.intervalIntegrable; fun_prop)

end GelfondSarnak.Fourier
