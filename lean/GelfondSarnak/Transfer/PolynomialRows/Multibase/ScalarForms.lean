module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.RationalScalarCount
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.DifferenceCaseAvoidance

@[expose] public section

/-! The two original scalar contributions have an exact monomial form
in the second multiplier. Same-group terms are combined before counting. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- The actual second-multiplier numerator, adding the two contributions
precisely when their original group is the same. -/
def referenceScalarNumerator (sameGroup : Bool) (a b : ℤ) : ℤ :=
  if sameGroup then a + b else b

/-- The part depending only on the first original multiplier. -/
def referenceScalarConstant (sameGroup : Bool) (a : ℤ) (R clearing : ℕ)
    (leading firstMultiplier : ℝ) (degree : ℕ) : ℝ :=
  if sameGroup then 0 else (a : ℝ) / R * clearing * leading * firstMultiplier ^ degree

/-- The actual two original scalar terms, before any monomial rewrite. -/
def twoTermScalar (sameGroup : Bool) (a b : ℤ) (R clearing : ℕ)
    (leading firstMultiplier secondMultiplier : ℝ) (degree : ℕ) : ℝ :=
  (a : ℝ) / R * clearing * leading *
    (if sameGroup then secondMultiplier else firstMultiplier) ^ degree +
    (b : ℝ) / R * clearing * leading * secondMultiplier ^ degree

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The actual scalar
is exactly a single monomial in the second multiplier plus its original
first-multiplier constant; same-group contributions are added exactly. -/
theorem twoTermScalar_eq (sameGroup : Bool) (a b : ℤ) (R clearing : ℕ)
    (leading firstMultiplier secondMultiplier : ℝ) (degree : ℕ) :
    twoTermScalar sameGroup a b R clearing leading firstMultiplier secondMultiplier degree =
      ((referenceScalarNumerator sameGroup a b : ℝ) / R * clearing * leading) *
        secondMultiplier ^ degree +
      referenceScalarConstant sameGroup a R clearing leading firstMultiplier degree := by
  cases sameGroup <;>
    simp only [twoTermScalar, referenceScalarNumerator, referenceScalarConstant,
      Bool.false_eq_true, if_false, if_true, Int.cast_add] <;> ring

/-- Combining original same-group contributions pays no more than their
unchanged two-term rational coefficient mass. -/
theorem referenceScalarNumerator_mass (sameGroup : Bool) (a b : ℤ) (R : ℕ) :
    |(referenceScalarNumerator sameGroup a b : ℝ) / R| ≤ |(a : ℝ) / R| + |(b : ℝ) / R| := by
  cases sameGroup
  · simp only [referenceScalarNumerator, Bool.false_eq_true, if_false]
    linarith [abs_nonneg ((a : ℝ) / R)]
  · simpa only [referenceScalarNumerator, if_true, Int.cast_add, add_div] using
      abs_add_le ((a : ℝ) / R) ((b : ℝ) / R)

/-- Paper: b:mb-slopeleading. The original rational combination of
the two genuine constant rows is exactly the explicit two-term scalar.
The auxiliary clearing degree and the true monomial degree stay separate. -/
theorem RowRepresentation.originalRationalScalar_twoTerm {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (auxiliaryDegree degree R : ℕ)
    (first second : κ) (a b n : ℤ) (sameGroup : Bool)
    (leading firstMultiplier secondMultiplier : ℝ)
    (hfirst : (rows first).eval (n : ℝ) = leading *
      (if sameGroup then secondMultiplier else firstMultiplier) ^ degree)
    (hsecond : (rows second).eval (n : ℝ) = leading * secondMultiplier ^ degree) :
    representation.originalRationalScalar auxiliaryDegree R (twoRowCoefficients first second a b) n =
      twoTermScalar sameGroup a b R (constraintDenominator auxiliaryDegree representation.denominator)
        leading firstMultiplier secondMultiplier degree := by
  rw [representation.originalRationalScalar_two, hfirst, hsecond]
  unfold twoTermScalar
  ring

/-- The actual top divided derivative remains available at its original
degree even when the row list has a larger auxiliary cutoff. -/
theorem actual_leading_row_at_auxiliary_cutoff {Position Group : Type*}
    (P : ℝ[X]) {degree cutoff : ℕ} (hdegree : 2 ≤ degree) (hcutoff : degree ≤ cutoff)
    (hP : P.natDegree ≤ degree) (multiplier position : Position → ℝ)
    (constant : Group → ℝ) (i : Position) (n : ℝ) :
    (originalRows cutoff (fun a => scaledInputPolynomial P (multiplier a) (position a)) constant
      (originalDerivativeLabel cutoff i degree hdegree hcutoff)).eval n =
      P.coeff degree * multiplier i ^ degree := by
  rw [originalDerivativeLabel_eval, taylor_coeff,
    hasseDeriv_top_of_degree_le _ degree (scaledInputPolynomial_natDegree P hP _ _), eval_C,
    scaledInputPolynomial_top P hP]

end
end GelfondSarnak.Transfer.PolynomialRows
