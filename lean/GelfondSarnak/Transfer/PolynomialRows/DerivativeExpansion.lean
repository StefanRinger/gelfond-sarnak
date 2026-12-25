module

public import GelfondSarnak.Transfer.PolynomialRows.ConstraintMeans

@[expose] public section

/-! Exact higher-order normalized derivative models on the unchanged original polynomial list. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- A divided derivative is expressed on surviving original normalized
rows, with its single rational denominator and its actual error polynomial. -/
structure DerivativeExpansion {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
    (degree denominator : ℕ) (v : κ) (l : ℕ) where
  coefficient : κ → ℤ
  coefficient_supported : ∀ a, a ∉ active → coefficient a = 0
  coefficient_ordered : ∀ a, order a < order v + l → coefficient a = 0
  numerator : ℤ[X]
  error : ℝ[X]
  identity : hasseDeriv l (normalizedRow rows order denominator v) =
    (∑ a, C (coefficient a : ℝ) * normalizedRow rows order denominator a) +
      C ((constraintDenominator degree denominator : ℝ)⁻¹) * numerator.map (Int.castRingHom ℝ) + error

/-- The zero derivative has the exact zero expansion. -/
def DerivativeExpansion.zero {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
    (degree denominator : ℕ) (v : κ) (l : ℕ)
    (hzero : hasseDeriv l (rows v) = 0) :
    DerivativeExpansion rows order active degree denominator v l where
  coefficient := fun _ => 0
  coefficient_supported := by simp
  coefficient_ordered := by simp
  numerator := 0
  error := 0
  identity := by simp [normalizedRow, hasseDeriv_C_mul, hzero]

/-- The exact derivative expansion coming from one higher original row identity. -/
def RowRepresentation.derivativeExpansion {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ)
    (v a : κ) (l c : ℕ) (hl : 1 ≤ l)
    (hv : order v ≤ degree) (horder : order a = order v + l)
    (hderivative : hasseDeriv l (rows v) = C (c : ℝ) * rows a) :
    DerivativeExpansion rows order active degree representation.denominator v l where
  coefficient := fun w => (c : ℤ) * rescaledCoefficient representation.denominator (order v) (order w)
    (representation.coefficient a w)
  coefficient_supported := by
    intro w hw
    simp [rescaledCoefficient, representation.coefficient_supported a w hw]
  coefficient_ordered := by
    intro w hw
    simp [rescaledCoefficient, representation.coefficient_ordered a w (by omega)]
  numerator := C ((representation.denominator : ℤ) ^ (degree + 2 - (order v + 1))) *
    (C (c : ℤ) * representation.integerPart a)
  error := C (c : ℝ) *
    (C (((representation.denominator : ℝ) ^ (order v + 1))⁻¹) * representation.error a)
  identity := by
    have hh := representation.normalized_derivative_identity v a l c hl horder hderivative
    have hJ := integerPart_common_denominator (C (c : ℤ) * representation.integerPart a)
      representation.denominator_pos (show order v + 1 ≤ degree + 2 by omega)
    have hsum : (∑ w, C (((c : ℤ) * rescaledCoefficient representation.denominator (order v) (order w)
        (representation.coefficient a w) : ℤ) : ℝ) * normalizedRow rows order representation.denominator w) =
        C (c : ℝ) * ∑ w, C (rescaledCoefficient representation.denominator (order v) (order w)
          (representation.coefficient a w) : ℝ) * normalizedRow rows order representation.denominator w := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      simp only [Int.cast_mul, Int.cast_natCast, C_mul, mul_assoc]
    rw [hsum]
    simp only [constraintDenominator, Nat.cast_pow]
    rw [← hJ]
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast]
    rw [hh]
    ring

/-- Paper: b:sp-rows, b:sp-avoid.
The derivative closure of the actual original rows also has the explicit
uniform binomial coefficient bound required after normalization. -/
theorem originalRows_derivative_closure_bound {Position Group : Type*} {degree : ℕ}
    (hdegree : 2 ≤ degree) (polynomial : Position → ℝ[X]) (constant : Group → ℝ)
    (hpolynomial : ∀ i, (polynomial i).natDegree ≤ degree)
    (a : OriginalLabel Position Group degree) (l : ℕ) (hl : 1 ≤ l) :
    hasseDeriv l (originalRows degree polynomial constant a) = 0 ∨
      ∃ (v : OriginalLabel Position Group degree) (c : ℕ),
        originalOrder degree v = originalOrder degree a + l ∧ c ≤ 2 ^ degree ∧
        hasseDeriv l (originalRows degree polynomial constant a) =
          C (c : ℝ) * originalRows degree polynomial constant v := by
  rcases a with ⟨i, k⟩ | i
  · simp only [originalRows]
    rw [hasseDeriv_iterate_eq_C]
    by_cases hlarge : degree < k.val + 2 + l
    · left
      rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ ((hpolynomial i).trans_lt hlarge), mul_zero]
    · right
      let next : Fin (degree - 1) := ⟨k.val + l, by omega⟩
      refine ⟨Sum.inl (i, next), (k.val + 2 + l).choose l, ?_, derivative_binomial_bound (by omega), ?_⟩
      · simp only [originalOrder, next]
        omega
      · simp only [originalRows, next, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · left
    exact hasseDeriv_C l _ (by omega)

end
end GelfondSarnak.Transfer.PolynomialRows
