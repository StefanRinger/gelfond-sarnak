module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.Budget

@[expose] public section

/-! The exact original scalar test forces avoidance of every enlarged surviving-row combination. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The actual scalar rational combination of the original rows before substitution. -/
def RowRepresentation.originalRationalScalar {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree R : ℕ) (q : κ → ℤ) (n : ℤ) : ℝ :=
  ∑ a, ((q a : ℝ) / R) * ((constraintDenominator degree representation.denominator : ℝ) * (rows a).eval (n : ℝ))

/-- Paper: b:sp-rows, b:sp-scalar.
The exact rational identity uses only the unchanged surviving labels;
all removed labels have zero coefficient and no new row is introduced. -/
theorem RowRepresentation.rational_combination_identity_survivors {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree R : ℕ) (q : κ → ℤ) (n : ℤ) :
    representation.originalRationalScalar degree R q n =
      (∑ v : active, ((representation.rationalCoefficient degree q v : ℝ) / R) * (rows v).eval (n : ℝ)) +
        (representation.rationalConstant degree q n : ℝ) / R + representation.rationalError degree R q n := by
  have hsum : (∑ v, ((representation.rationalCoefficient degree q v : ℝ) / R) * (rows v).eval (n : ℝ)) =
      ∑ v : active, ((representation.rationalCoefficient degree q v : ℝ) / R) * (rows v).eval (n : ℝ) := by
    calc
      _ = ∑ v ∈ active, ((representation.rationalCoefficient degree q v : ℝ) / R) * (rows v).eval (n : ℝ) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ active)
        intro v hv hnot
        rw [representation.rationalCoefficient_supported degree q v hnot]
        simp
      _ = _ := (Finset.sum_coe_sort _ _).symm
  exact (representation.rational_combination_identity degree R q n).trans (by rw [hsum])

end
end GelfondSarnak.Transfer.PolynomialRows
