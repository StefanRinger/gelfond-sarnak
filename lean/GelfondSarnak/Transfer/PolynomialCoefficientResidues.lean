import GelfondSarnak.Transfer.PolynomialResidueWords

/-! # Exact coefficient reduction for polynomial floor words

Every real coefficient is reduced by an integer multiple of the actual
positive output modulus. At integer arguments the discarded polynomial
has integer values divisible by that same modulus. The normalized
coefficient vector therefore gives exactly the original floor residues.
No restriction to rational or integer polynomial coefficients is made.
-/

set_option autoImplicit false
noncomputable section
open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets

/-- The real representative obtained by subtracting an integer multiple
of the actual positive modulus. -/
def coefficientResidue (modulus : ℕ) (value : ℝ) : ℝ :=
  value - (modulus : ℝ) * (Int.floor (value / (modulus : ℝ)) : ℝ)

/-- Paper: b:cons-few-words. The genuine coefficient representative
lies in the half-open interval determined by the original modulus. -/
theorem coefficientResidue_mem {modulus : ℕ} (hmodulus : 0 < modulus)
    (value : ℝ) :
    0 ≤ coefficientResidue modulus value ∧ coefficientResidue modulus value < modulus := by
  have hm : (0 : ℝ) < modulus := by exact_mod_cast hmodulus
  have hlo := mul_le_mul_of_nonneg_left (Int.floor_le (value / (modulus : ℝ))) hm.le
  have hhi := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (value / (modulus : ℝ))) hm
  have hcancel : (modulus : ℝ) * (value / (modulus : ℝ)) = value := by
    field_simp [hm.ne']
  rw [hcancel] at hlo hhi
  unfold coefficientResidue
  constructor <;> nlinarith

/-- The actual normalized coefficient vector, including the constant
coefficient and every coefficient through the given degree bound. -/
def polynomialResidueCoefficients (modulus degree : ℕ) (P : Polynomial ℝ) :
    Fin (degree + 1) → ℝ :=
  fun i => coefficientResidue modulus (P.coeff i.val)

/-- Evaluation of the supplied finite coefficient vector. -/
def coefficientVectorEval {degree : ℕ} (coefficient : Fin (degree + 1) → ℝ)
    (argument : ℝ) : ℝ :=
  ∑ i : Fin (degree + 1), coefficient i * argument ^ i.val

/-- The actual integer value removed from the coefficient vector before
multiplication by the original modulus. -/
def polynomialCoefficientQuotient (modulus degree : ℕ) (P : Polynomial ℝ)
    (n : ℕ) : ℤ :=
  ∑ i : Fin (degree + 1), Int.floor (P.coeff i.val / (modulus : ℝ)) * (n : ℤ) ^ i.val

/-- Paper: b:cons-few-words. Exact evaluation of the original real
polynomial as its reduced coefficient vector plus a literal integer
multiple of the original output modulus. -/
theorem polynomial_eval_coefficientResidues (modulus degree : ℕ)
    (P : Polynomial ℝ) (hdegree : P.natDegree ≤ degree) (n : ℕ) :
    P.eval (n : ℝ) =
      coefficientVectorEval (polynomialResidueCoefficients modulus degree P) (n : ℝ) +
        (((modulus : ℤ) * polynomialCoefficientQuotient modulus degree P n : ℤ) : ℝ) := by
  have heval : P.eval (n : ℝ) =
      ∑ i : Fin (degree + 1), P.coeff i.val * (n : ℝ) ^ i.val := by
    rw [eval_eq_sum_range' (show P.natDegree < degree + 1 by omega)]
    symm
    rw [Fin.sum_univ_eq_sum_range (f := fun i => P.coeff i * (n : ℝ) ^ i)]
  rw [heval]
  simp only [coefficientVectorEval, polynomialResidueCoefficients,
    coefficientResidue, polynomialCoefficientQuotient, Int.cast_mul,
    Int.cast_natCast, Int.cast_sum, Int.cast_pow, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Paper: b:cons-few-words. Integer-floor residues are unchanged
by the actual coefficient reduction, including negative original floors. -/
theorem polynomial_floor_residue_coefficientResidues (modulus degree : ℕ)
    (P : Polynomial ℝ) (hdegree : P.natDegree ≤ degree) (n : ℕ) :
    (Int.floor (P.eval (n : ℝ)) : ZMod modulus) =
      (Int.floor (coefficientVectorEval
        (polynomialResidueCoefficients modulus degree P) (n : ℝ)) : ZMod modulus) := by
  let quotient : ℤ := (modulus : ℤ) * polynomialCoefficientQuotient modulus degree P n
  have hargument : P.eval (n : ℝ) =
      coefficientVectorEval (polynomialResidueCoefficients modulus degree P) (n : ℝ) -
        ((-quotient : ℤ) : ℝ) := by
    rw [polynomial_eval_coefficientResidues modulus degree P hdegree n]
    simp only [Int.cast_neg, sub_neg_eq_add, quotient]
  rw [hargument, Int.floor_sub_intCast]
  simp only [Int.cast_sub, Int.cast_neg, quotient, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, neg_zero, sub_zero]

/-- A literal integer cap for the values of a normalized coefficient
vector at the original positions of a word. -/
def polynomialWordValueCap (modulus degree length : ℕ) : ℕ :=
  modulus * (length + 1) ^ degree

/-- Paper: b:cons-few-words. The sum of the monomials through the
actual degree is bounded by the corresponding shifted power. This
gives the paper's value cap directly in the ordinary monomial basis. -/
theorem sum_monomials_le_shifted_power (argument : ℝ) (hargument : 0 ≤ argument)
    (degree : ℕ) :
    (∑ i ∈ Finset.range (degree + 1), argument ^ i) ≤ (argument + 1) ^ degree := by
  induction degree with
  | zero => simp
  | succ degree ih =>
      rw [Finset.sum_range_succ]
      have hpower : argument ^ degree ≤ (argument + 1) ^ degree :=
        pow_le_pow_left₀ hargument (by linarith) degree
      calc
        _ ≤ (argument + 1) ^ degree + argument ^ (degree + 1) := by linarith
        _ ≤ (argument + 1) ^ degree + argument * (argument + 1) ^ degree := by
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left hpower hargument]
        _ = (argument + 1) ^ (degree + 1) := by rw [pow_succ]; ring

/-- Paper: b:cons-few-words. Actual normalized polynomial values
at original word positions are nonnegative and bounded by a fixed
integer cap, uniformly over every real coefficient vector in the cube. -/
theorem coefficientVectorEval_word_bounds {modulus degree length : ℕ}
    (coefficient : Fin (degree + 1) → ℝ)
    (hcoefficient : ∀ i, 0 ≤ coefficient i ∧ coefficient i ≤ modulus)
    (j : Fin length) :
    0 ≤ coefficientVectorEval coefficient (j.val : ℝ) ∧
      coefficientVectorEval coefficient (j.val : ℝ) ≤
        (polynomialWordValueCap modulus degree length : ℝ) := by
  have hj : (j.val : ℝ) + 1 ≤ (length : ℝ) + 1 := by
    exact_mod_cast (by omega : j.val + 1 ≤ length + 1)
  have hsum : (∑ i : Fin (degree + 1), (j.val : ℝ) ^ i.val) ≤
      ((j.val : ℝ) + 1) ^ degree := by
    rw [Fin.sum_univ_eq_sum_range]
    exact sum_monomials_le_shifted_power (j.val : ℝ) (by positivity) degree
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hcoefficient i).1 (by positivity)
  · calc
      coefficientVectorEval coefficient (j.val : ℝ)
          ≤ ∑ i : Fin (degree + 1), (modulus : ℝ) * (j.val : ℝ) ^ i.val := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_right (hcoefficient i).2 (by positivity)
      _ = (modulus : ℝ) * ∑ i : Fin (degree + 1), (j.val : ℝ) ^ i.val :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (modulus : ℝ) * ((j.val : ℝ) + 1) ^ degree :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ (modulus : ℝ) * ((length : ℝ) + 1) ^ degree :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hj degree) (Nat.cast_nonneg _)
      _ = (polynomialWordValueCap modulus degree length : ℝ) := by
        simp only [polynomialWordValueCap, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_add, Nat.cast_one]

/-- Paper: b:cons-few-words. Every word of the original full
real-polynomial family has an exact normalized coefficient vector.
The witness is constructed from its original real polynomial. -/
theorem polynomialResidueWord_has_bounded_coefficients {modulus degree length : ℕ}
    (hmodulus : 0 < modulus) (word : Fin length → ZMod modulus)
    (hword : word ∈ polynomialResidueWordSet modulus degree length) :
    ∃ coefficient : Fin (degree + 1) → ℝ,
      (∀ i, 0 ≤ coefficient i ∧ coefficient i < modulus) ∧
      ∀ j : Fin length,
        (Int.floor (coefficientVectorEval coefficient (j.val : ℝ)) : ZMod modulus) = word j := by
  obtain ⟨P, hdegree, hvalues⟩ := hword
  refine ⟨polynomialResidueCoefficients modulus degree P, ?_, ?_⟩
  · intro i
    exact coefficientResidue_mem hmodulus (P.coeff i.val)
  · intro j
    exact (polynomial_floor_residue_coefficientResidues modulus degree P hdegree j.val).symm.trans
      (hvalues j)

end GelfondSarnak.Transfer
