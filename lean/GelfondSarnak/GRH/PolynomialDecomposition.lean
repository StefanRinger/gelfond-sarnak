import GelfondSarnak.GRH.PolynomialMajorArcBounds
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! # Removing the prescribed top monomial in the degree induction -/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- The lower polynomial after removing the coefficient at the specified
positive degree; it also covers polynomials of smaller actual degree. -/
def polynomialLowerPart (polynomial : Polynomial ℝ) (degree : ℕ) : Polynomial ℝ :=
  polynomial - Polynomial.monomial (degree + 1) (polynomial.coeff (degree + 1))

/-- Paper: a:polynomial-twist. Removing the prescribed top coefficient
lowers the degree bound even when that coefficient was already zero. -/
theorem natDegree_polynomialLowerPart_le (polynomial : Polynomial ℝ) (degree : ℕ)
    (hdegree : polynomial.natDegree ≤ degree + 1) :
    (polynomialLowerPart polynomial degree).natDegree ≤ degree := by
  apply Polynomial.natDegree_le_of_degree_le
  apply (Polynomial.degree_le_iff_coeff_zero _ _).mpr
  intro index hindex
  have hindexNat : degree < index := by exact_mod_cast hindex
  by_cases heq : index = degree + 1
  · subst index
    simp [polynomialLowerPart, Polynomial.coeff_sub, Polynomial.coeff_monomial]
  · have hlarge : polynomial.natDegree < index := by omega
    simp only [polynomialLowerPart, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlarge,
      Polynomial.coeff_monomial, if_neg (Ne.symm heq), sub_zero]

/-- Paper: a:polynomial-twist. The degree split is an exact evaluation
identity with the original arbitrary real top coefficient. -/
theorem polynomial_eval_lowerPart (polynomial : Polynomial ℝ) (degree : ℕ) (input : ℝ) :
    polynomial.eval input = (polynomialLowerPart polynomial degree).eval input +
      polynomial.coeff (degree + 1) * input ^ (degree + 1) := by
  simp only [polynomialLowerPart, Polynomial.eval_sub, Polynomial.eval_monomial]
  ring

/-- Paper: a:polynomial-twist. Every top coefficient admits the exact
rational-part plus remainder representation used by the major-arc theorem. -/
theorem polynomial_eval_rational_split (polynomial : Polynomial ℝ) (degree : ℕ)
    (numerator : ℤ) (modulus : ℕ) (input : ℝ) :
    polynomial.eval input = (polynomialLowerPart polynomial degree).eval input +
      ((numerator : ℝ) / (modulus : ℝ) +
        (polynomial.coeff (degree + 1) - (numerator : ℝ) / (modulus : ℝ))) *
          input ^ (degree + 1) := by
  have hcoefficient : (numerator : ℝ) / (modulus : ℝ) +
      (polynomial.coeff (degree + 1) - (numerator : ℝ) / (modulus : ℝ)) =
        polynomial.coeff (degree + 1) := by ring
  rw [hcoefficient]
  exact polynomial_eval_lowerPart polynomial degree input

end
end GelfondSarnak.GRH
