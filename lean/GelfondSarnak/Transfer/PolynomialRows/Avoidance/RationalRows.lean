module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.RationalCore

@[expose] public section

/-! Rational combinations of the actual original rows retain an exact common rational denominator.
-/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The factor left after the selected denominator is canceled from `b'`. -/
def rowClearingFactor (degree denominator : ℕ) : ℕ := denominator ^ (degree + 1)

/-- The enlarged denominator is the original denominator times the exact clearing factor. -/
theorem constraintDenominator_eq_factor (degree denominator : ℕ) :
    constraintDenominator degree denominator = rowClearingFactor degree denominator * denominator := by
  unfold constraintDenominator rowClearingFactor
  rw [show degree + 2 = (degree + 1) + 1 by omega, pow_succ]

/-- The selected original row identities retain the exact, unrestricted integer polynomial value. -/
theorem RowRepresentation.cleared_row_eval {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ) (a : κ) (n : ℤ) :
    (constraintDenominator degree representation.denominator : ℝ) * (rows a).eval (n : ℝ) =
      (rowClearingFactor degree representation.denominator : ℝ) *
        ((∑ v, (representation.coefficient a v : ℝ) * (rows v).eval (n : ℝ)) +
          ((representation.integerPart a).eval n : ℤ) + (representation.error a).eval (n : ℝ)) := by
  have hh := congrArg (fun P : ℝ[X] => P.eval (n : ℝ)) (representation.identity a)
  simp only [eval_mul, eval_C, eval_add, eval_finsetSum, integer_polynomial_eval_cast] at hh
  rw [constraintDenominator_eq_factor, Nat.cast_mul, mul_assoc, hh]

/-- The exact integer numerator of a surviving coefficient after rational original-row substitution.
-/
def RowRepresentation.rationalCoefficient {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ) (q : κ → ℤ) (v : κ) : ℤ :=
  (rowClearingFactor degree representation.denominator : ℤ) * ∑ a, q a * representation.coefficient a v

/-- The exact integer numerator of the unrestricted constant term at the original integer point. -/
def RowRepresentation.rationalConstant {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ) (q : κ → ℤ) (n : ℤ) : ℤ :=
  (rowClearingFactor degree representation.denominator : ℤ) * ∑ a, q a * (representation.integerPart a).eval n

/-- The real error left by the same exact rational substitution. -/
def RowRepresentation.rationalError {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree R : ℕ) (q : κ → ℤ) (n : ℤ) : ℝ :=
  (rowClearingFactor degree representation.denominator : ℝ) *
    ∑ a, ((q a : ℝ) / R) * (representation.error a).eval (n : ℝ)

/-- The exact rational surviving coefficient is the finite weighted column sum. -/
theorem RowRepresentation.rationalCoefficient_div {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree R : ℕ) (q : κ → ℤ) (v : κ) :
    (representation.rationalCoefficient degree q v : ℝ) / R =
      ∑ a, (rowClearingFactor degree representation.denominator : ℝ) * ((q a : ℝ) / R) *
        (representation.coefficient a v : ℝ) := by
  simp only [rationalCoefficient, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- The rational constant is the same finite combination of exact integer polynomial values. -/
theorem RowRepresentation.rationalConstant_div {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree R : ℕ) (q : κ → ℤ) (n : ℤ) :
    (representation.rationalConstant degree q n : ℝ) / R =
      ∑ a, (rowClearingFactor degree representation.denominator : ℝ) * ((q a : ℝ) / R) *
        (((representation.integerPart a).eval n : ℤ) : ℝ) := by
  simp only [rationalConstant, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- Paper: b:sp-rows, b:sp-scalar, b:sp-avoid.
Substituting the selected identities into a rational combination of
original rows constructs all rational surviving coefficients, the exact
integer constant, and the actual error. Arbitrarily large integer
polynomials remain unchanged in the constant term. -/
theorem RowRepresentation.rational_combination_identity {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree R : ℕ) (q : κ → ℤ) (n : ℤ) :
    (∑ a, ((q a : ℝ) / R) * ((constraintDenominator degree representation.denominator : ℝ) * (rows a).eval (n : ℝ))) =
      (∑ v, ((representation.rationalCoefficient degree q v : ℝ) / R) * (rows v).eval (n : ℝ)) +
        (representation.rationalConstant degree q n : ℝ) / R + representation.rationalError degree R q n := by
  have hrow (a : κ) :
      ((q a : ℝ) / R) * ((constraintDenominator degree representation.denominator : ℝ) * (rows a).eval (n : ℝ)) =
      (∑ v, ((rowClearingFactor degree representation.denominator : ℝ) * ((q a : ℝ) / R) *
        (representation.coefficient a v : ℝ)) * (rows v).eval (n : ℝ)) +
      (rowClearingFactor degree representation.denominator : ℝ) * ((q a : ℝ) / R) *
        (((representation.integerPart a).eval n : ℤ) : ℝ) +
      (rowClearingFactor degree representation.denominator : ℝ) * ((q a : ℝ) / R) *
        (representation.error a).eval (n : ℝ) := by
    rw [representation.cleared_row_eval]
    simp only [mul_add, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro v hv
        ring
      · ring
    · ring
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.sum_mul, ← representation.rationalCoefficient_div]
    · exact (representation.rationalConstant_div degree R q n).symm
  · unfold rationalError
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring

/-- Removed original labels never reappear among the rational surviving coefficients. -/
theorem RowRepresentation.rationalCoefficient_supported {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ) (q : κ → ℤ) (v : κ)
    (hv : v ∉ active) : representation.rationalCoefficient degree q v = 0 := by
  simp only [rationalCoefficient, representation.coefficient_supported _ v hv, mul_zero,
    Finset.sum_const_zero]

end
end GelfondSarnak.Transfer.PolynomialRows
