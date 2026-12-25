module

public import GelfondSarnak.Local.RootTaylorReturn

@[expose] public section

/-! # The original retained-offset polynomial at a last active draw -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Polynomial Targets

/-- The actual offset after fixing the partner and all other coordinates. No lower coefficient is
discarded. -/
def offsetPolynomial (P : ℝ[X]) (start step referenceValue modulus : ℝ) : ℝ[X] :=
  scaledTaylor P start step modulus - C (referenceValue / modulus)

/-- Paper: original offset marginals in b:local-window. The offset polynomial evaluates to the
literal original polynomial difference. -/
theorem offsetPolynomial_eval (P : ℝ[X]) (start step referenceValue modulus p : ℝ) :
    (offsetPolynomial P start step referenceValue modulus).eval p =
      (P.eval (start + step * p) - referenceValue) / modulus := by
  rw [offsetPolynomial, eval_sub, eval_C, scaledTaylor_eval]
  ring

/-- Paper: original offset marginals in b:local-window. Translation, scaling and subtracting the
fixed reference value do not increase the degree. -/
theorem offsetPolynomial_natDegree_le (P : ℝ[X]) (start step referenceValue modulus : ℝ) :
    (offsetPolynomial P start step referenceValue modulus).natDegree ≤ P.natDegree := by
  rw [offsetPolynomial, natDegree_sub_C]
  exact scaledTaylor_natDegree P start step modulus

/-- Paper: original offset marginals in b:local-window. Every nonconstant top coefficient is
independent of the original start and the fixed reference value. -/
theorem offsetPolynomial_coeff_top (P : ℝ[X]) {s : ℕ} (hs : 1 ≤ s)
    (hP : P.natDegree = s) (start step referenceValue modulus : ℝ) :
    (offsetPolynomial P start step referenceValue modulus).coeff s =
      P.leadingCoeff * step ^ s / modulus := by
  simp only [offsetPolynomial, coeff_sub, coeff_C, show s ≠ 0 by omega, ite_false, sub_zero,
    scaledTaylor_coeff_top P hP]
  ring

/-- Paper: original offset marginals in b:local-window. A nonzero active step and modulus preserve
the exact positive degree of the original polynomial. -/
theorem offsetPolynomial_natDegree (P : ℝ[X]) {s : ℕ} (hs : 1 ≤ s)
    (hP : P.natDegree = s) (start referenceValue : ℝ) {step modulus : ℝ}
    (hstep : step ≠ 0) (hmodulus : modulus ≠ 0) :
    (offsetPolynomial P start step referenceValue modulus).natDegree = s := by
  apply natDegree_eq_of_le_of_coeff_ne_zero ((offsetPolynomial_natDegree_le P start step referenceValue modulus).trans_eq hP)
  rw [offsetPolynomial_coeff_top P hs hP]
  have hPne : P ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hP
    omega
  exact div_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hPne) (pow_ne_zero _ hstep)) hmodulus

/-- Paper: original offset marginals in b:local-window. Every retained label has exactly the
reference leading coefficient, without any condition on its lower coefficients. -/
theorem retained_offsetPolynomial_coeff {shape : LocalShape} (fixed : LocalFixed shape)
    (datum : LocalDatum shape) (label : LocalLabel shape) (hlabel : label ∈ fixed.retained)
    (start step referenceValue modulus : ℝ) :
    (offsetPolynomial (datum.polynomial label) start step referenceValue modulus).coeff shape.degree =
      datum.leading fixed.reference.1 * step ^ shape.degree / modulus := by
  rw [offsetPolynomial_coeff_top _ shape.degree_pos (datum.exactDegree label), datum.leading_eq,
    (fixed.retained_group_base label hlabel).1]

/-- Paper: original offset marginals in b:local-window. In the affine branch the exact original
offset is its retained slope times the untouched draw plus a fixed constant. -/
theorem affine_offsetPolynomial_eval {shape : LocalShape} (fixed : LocalFixed shape)
    (datum : LocalDatum shape) (hs : shape.degree = 1)
    (label : LocalLabel shape) (hlabel : label ∈ fixed.retained)
    (start referenceValue modulus p : ℝ) :
    (offsetPolynomial (datum.polynomial label) start 1 referenceValue modulus).eval p =
      p * (datum.leading fixed.reference.1 / modulus) +
        ((datum.polynomial label).eval start - referenceValue) / modulus := by
  have hP : (datum.polynomial label).natDegree ≤ 1 := by rw [datum.exactDegree, hs]
  have heval : (datum.polynomial label).eval (start + p) =
      (datum.polynomial label).eval start + datum.leading fixed.reference.1 * p := by
    have heq := eq_X_add_C_of_natDegree_le_one hP
    rw [heq]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    have hlead : (datum.polynomial label).coeff 1 = datum.leading fixed.reference.1 := by
      rw [← hs, ← datum.exactDegree label]
      exact (datum.leading_eq label).trans (congrArg datum.leading (fixed.retained_group_base label hlabel).1)
    rw [hlead]
    ring
  rw [offsetPolynomial_eval, one_mul, heval]
  ring

end GelfondSarnak.Local
