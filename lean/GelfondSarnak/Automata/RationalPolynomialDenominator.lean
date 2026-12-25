import GelfondSarnak.Automata.ProgressionIntervalFibres
import GelfondSarnak.Automata.HighPrefixDigits
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Actual positive denominator presentations of rational polynomials

A common positive denominator and its integer polynomial are constructed
by finite polynomial induction. The degree is preserved. For a polynomial
which takes integer values on positive inputs, its actual floor supplies
the integer value and the scaled evaluation identity is proved.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- The original integer-value condition, only on positive natural inputs. -/
def IntegerValuedOnPositive (polynomial : Polynomial ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ value : ℤ, (value : ℚ) = polynomial.eval (n : ℚ)

/-- The literal integer value of an integer-valued rational polynomial. -/
def rationalPolynomialIntegerValue (polynomial : Polynomial ℚ) (n : ℕ) : ℤ :=
  Int.floor (polynomial.eval (n : ℚ))

/-- Paper: b:z1-pull. Every rational polynomial has an actual
positive integer denominator and an actual integer polynomial multiple.
The construction uses only the original finitely many coefficients. -/
theorem exists_positive_integer_polynomial_multiple (polynomial : Polynomial ℚ) :
    ∃ denominator : ℕ, 0 < denominator ∧ ∃ integerPolynomial : Polynomial ℤ,
      integerPolynomial.map (Int.castRingHom ℚ) =
        Polynomial.C (denominator : ℚ) * polynomial := by
  induction polynomial using Polynomial.induction_on' with
  | add first second hfirst hsecond =>
    obtain ⟨firstDenominator, hfirstPositive, firstInteger, hfirstMap⟩ := hfirst
    obtain ⟨secondDenominator, hsecondPositive, secondInteger, hsecondMap⟩ := hsecond
    refine ⟨firstDenominator * secondDenominator, mul_pos hfirstPositive hsecondPositive,
      Polynomial.C (secondDenominator : ℤ) * firstInteger +
        Polynomial.C (firstDenominator : ℤ) * secondInteger, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Int.coe_castRingHom, Int.cast_natCast, hfirstMap, hsecondMap, Nat.cast_mul, Polynomial.C_mul]
    ring
  | monomial degree coefficient =>
    refine ⟨coefficient.den, coefficient.den_pos, Polynomial.monomial degree coefficient.num, ?_⟩
    simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial,
      Int.coe_castRingHom, Rat.den_mul_eq_num]

/-- Paper: b:z1-pull. Clearing a positive denominator preserves
the original polynomial degree, so a nonconstant input remains nonconstant. -/
theorem integer_polynomial_multiple_natDegree (polynomial : Polynomial ℚ)
    (denominator : ℕ) (hdenominator : 0 < denominator) (integerPolynomial : Polynomial ℤ)
    (hmap : integerPolynomial.map (Int.castRingHom ℚ) =
      Polynomial.C (denominator : ℚ) * polynomial) :
    integerPolynomial.natDegree = polynomial.natDegree := by
  have h := congrArg Polynomial.natDegree hmap
  rw [Polynomial.natDegree_map_eq_of_injective
    (show Function.Injective (Int.castRingHom ℚ) from by intro a b h; exact Int.cast_injective h),
    Polynomial.natDegree_C_mul (by exact_mod_cast hdenominator.ne' : (denominator : ℚ) ≠ 0)] at h
  exact h

/-- Paper: b:z1-pull. The literal floor is the original integer
value at every positive input of an integer-valued rational polynomial. -/
theorem rationalPolynomialIntegerValue_cast (polynomial : Polynomial ℚ)
    (hinteger : IntegerValuedOnPositive polynomial) (n : ℕ) (hn : 1 ≤ n) :
    (rationalPolynomialIntegerValue polynomial n : ℚ) = polynomial.eval (n : ℚ) := by
  obtain ⟨value, hvalue⟩ := hinteger n hn
  unfold rationalPolynomialIntegerValue
  rw [← hvalue, Int.floor_intCast]

/-- Paper: b:z1-pull. The actual positive integer values admit one proved denominator presentation
with exactly the original degree. The denominator and the scaled polynomial are constructed, not
assumed. -/
theorem exists_integer_valued_polynomial_presentation (polynomial : Polynomial ℚ)
    (hinteger : IntegerValuedOnPositive polynomial) :
    ∃ denominator : ℕ, 0 < denominator ∧ ∃ integerPolynomial : Polynomial ℤ,
      integerPolynomial.natDegree = polynomial.natDegree ∧
        ∀ n : ℕ, 1 ≤ n →
          (denominator : ℤ) * rationalPolynomialIntegerValue polynomial n =
            integerPolynomial.eval (n : ℤ) := by
  obtain ⟨denominator, hdenominator, integerPolynomial, hmap⟩ :=
    exists_positive_integer_polynomial_multiple polynomial
  refine ⟨denominator, hdenominator, integerPolynomial,
    integer_polynomial_multiple_natDegree polynomial denominator hdenominator integerPolynomial hmap, ?_⟩
  intro n hn
  have heval : ((integerPolynomial.eval (n : ℤ) : ℤ) : ℚ) =
      (denominator : ℚ) * polynomial.eval (n : ℚ) := by
    calc
      _ = (integerPolynomial.map (Int.castRingHom ℚ)).eval (n : ℚ) := by
        symm
        simpa only [Int.coe_castRingHom, Int.cast_natCast] using
          Polynomial.eval_map_apply (p := integerPolynomial) (f := Int.castRingHom ℚ) (n : ℤ)
      _ = (Polynomial.C (denominator : ℚ) * polynomial).eval (n : ℚ) := by rw [hmap]
      _ = _ := by rw [Polynomial.eval_mul, Polynomial.eval_C]
  rw [← rationalPolynomialIntegerValue_cast polynomial hinteger n hn] at heval
  exact_mod_cast heval.symm

end
end GelfondSarnak.Automata
