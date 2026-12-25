module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.Coefficients

@[expose] public section

/-! Sparse integer coefficients reconstruct the actual scalar phases in
the original row list, even when the two selected row labels coincide. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Two contributions on the original row list; repeated labels add. -/
def twoRowCoefficients {κ : Type*} (first second : κ) (a b : ℤ) : κ → ℤ :=
  fun i => (if i = first then a else 0) + (if i = second then b else 0)

/-- Sparse reconstruction keeps both original row contributions exactly. -/
theorem twoRowCoefficients_sum {κ : Type*} [Fintype κ]
    (first second : κ) (a b : ℤ) (R : ℝ) (value : κ → ℝ) :
    (∑ i, (twoRowCoefficients first second a b i : ℝ) / R * value i) =
      (a : ℝ) / R * value first + (b : ℝ) / R * value second := by
  simp only [twoRowCoefficients, Int.cast_add, Int.cast_ite, Int.cast_zero, add_div, add_mul,
    Finset.sum_add_distrib, ite_div, ite_mul, zero_div, zero_mul]
  simp

/-- The complete rational coefficient mass is bounded by the two actual
contributions, with no distinct-label assumption. -/
theorem twoRowCoefficients_mass {κ : Type*} [Fintype κ]
    (first second : κ) (a b : ℤ) (R : ℝ) :
    (∑ i, |(twoRowCoefficients first second a b i : ℝ) / R|) ≤ |(a : ℝ) / R| + |(b : ℝ) / R| := by
  calc
    _ ≤ ∑ i, (|(if i = first then a else 0 : ℤ) / R| + |(if i = second then b else 0 : ℤ) / R|) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [twoRowCoefficients, Int.cast_add, add_div]
      exact abs_add_le _ _
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Int.cast_ite, Int.cast_zero, ite_div, zero_div, apply_ite abs, abs_zero]
      simp

/-- Every sparse integer coefficient has the original two-term height bound. -/
theorem twoRowCoefficients_height {κ : Type*}
    (first second : κ) (a b : ℤ) (i : κ) :
    |(twoRowCoefficients first second a b i : ℝ)| ≤ |(a : ℝ)| + |(b : ℝ)| := by
  simp only [twoRowCoefficients, Int.cast_add]
  apply (abs_add_le _ _).trans
  apply add_le_add <;> split_ifs <;> simp

/-- The exact original scalar function reads a sparse pair without changing
or bounding its integral polynomial part. -/
theorem RowRepresentation.originalRationalScalar_two {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree R : ℕ)
    (first second : κ) (a b n : ℤ) :
    representation.originalRationalScalar degree R (twoRowCoefficients first second a b) n =
      (a : ℝ) / R * ((constraintDenominator degree representation.denominator : ℝ) * (rows first).eval (n : ℝ)) +
        (b : ℝ) / R * ((constraintDenominator degree representation.denominator : ℝ) * (rows second).eval (n : ℝ)) := by
  exact twoRowCoefficients_sum first second a b R _

/-- Clearing a divisor into a common natural denominator retains the
intended rational coefficient exactly. -/
theorem cleared_divisor_coefficient {P R : ℕ} (hP : 1 ≤ P) (hR : 1 ≤ R) (hPR : P ∣ R) (a : ℤ) :
    (((a * (R / P : ℕ) : ℤ) : ℝ) / R) = (a : ℝ) / P := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hPR hPpos.ne']
  field_simp

end
end GelfondSarnak.Transfer.PolynomialRows
