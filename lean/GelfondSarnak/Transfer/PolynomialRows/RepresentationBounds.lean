module

public import GelfondSarnak.Transfer.PolynomialRows.Representation

@[expose] public section

/-! Quantitative matrix and error propagation for the exact row-elimination recursion. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The height controls the positive denominator and every signed integer coefficient. -/
def RowRepresentation.HeightBound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (H : ℝ) : Prop :=
  (representation.denominator : ℝ) ≤ H ∧ ∀ a v, |(representation.coefficient a v : ℝ)| ≤ H

/-- The single-row height uses the same convention. -/
def RowSubstitution.HeightBound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (relation : RowSubstitution rows order active removed) (A : ℝ) : Prop :=
  (relation.denominator : ℝ) ≤ A ∧ ∀ v, |(relation.coefficient v : ℝ)| ≤ A

/-- The identity matrix has height exactly at most one. -/
theorem RowRepresentation.initial_height {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) :
    (RowRepresentation.initial rows order).HeightBound 1 := by
  refine ⟨by simp [RowRepresentation.initial], ?_⟩
  intro a v
  by_cases hv : v = a <;> simp [RowRepresentation.initial, hv]

/-- A positive denominator forces every valid row height to be at least one. -/
theorem RowRepresentation.one_le_height {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) {H : ℝ}
    (hH : representation.HeightBound H) : 1 ≤ H :=
  (by exact_mod_cast representation.denominator_pos : (1 : ℝ) ≤ representation.denominator).trans hH.1

/-- A positive single-row denominator forces its valid height to be at least one. -/
theorem RowSubstitution.one_le_height {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (relation : RowSubstitution rows order active removed) {A : ℝ}
    (hA : relation.HeightBound A) : 1 ≤ A :=
  (by exact_mod_cast relation.denominator_pos : (1 : ℝ) ≤ relation.denominator).trans hA.1

/-- Paper: b:sp-rows.
One removal grows the shared denominator and every original-row coefficient
by at most the exact factor `2 A`, independently of the number of rows. -/
theorem RowRepresentation.remove_height {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (representation : RowRepresentation rows order active)
    (relation : RowSubstitution rows order active removed) {H A : ℝ}
    (hH : representation.HeightBound H) (hA : relation.HeightBound A) :
    (representation.remove relation).HeightBound (2 * A * H) := by
  have hH0 : 0 ≤ H := le_trans (by norm_num) (representation.one_le_height hH)
  have hA0 : 0 ≤ A := le_trans (by norm_num) (relation.one_le_height hA)
  refine ⟨?_, ?_⟩
  · change ((relation.denominator * representation.denominator : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    have hh := mul_le_mul hA.1 hH.1 (Nat.cast_nonneg _) hA0
    nlinarith [mul_nonneg hA0 hH0]
  · intro a v
    change |(updatedCoefficient representation relation a v : ℝ)| ≤ _
    by_cases hv : v = removed
    · simp only [updatedCoefficient, if_pos hv, Int.cast_zero, abs_zero]
      positivity
    · simp only [updatedCoefficient, if_neg hv, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      calc
        _ ≤ |(relation.denominator : ℝ) * (representation.coefficient a v : ℝ)| +
            |(representation.coefficient a removed : ℝ) * (relation.coefficient v : ℝ)| := abs_add_le _ _
        _ = (relation.denominator : ℝ) * |(representation.coefficient a v : ℝ)| +
            |(representation.coefficient a removed : ℝ)| * |(relation.coefficient v : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg relation.denominator)]
        _ ≤ A * H + H * A := add_le_add
          (mul_le_mul hA.1 (hH.2 a v) (abs_nonneg _) hA0)
          (mul_le_mul (hH.2 a removed) (hA.2 v) (abs_nonneg _) hH0)
        _ = _ := by ring

/-- Paper: b:sp-rows.
Every coefficient of the accumulated error obeys the exact recurrence
`A * oldError + H * newError`, before any asymptotic scale absorption. -/
theorem RowRepresentation.remove_error_coeff {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (representation : RowRepresentation rows order active)
    (relation : RowSubstitution rows order active removed) {H A oldError newError : ℝ}
    (hH : representation.HeightBound H) (hA : relation.HeightBound A)
    (hold : 0 ≤ oldError) (hnew : 0 ≤ newError) (a : κ) (i : ℕ)
    (hE : |(representation.error a).coeff i| ≤ oldError)
    (hEnew : |relation.error.coeff i| ≤ newError) :
    |((representation.remove relation).error a).coeff i| ≤ A * oldError + H * newError := by
  have hH0 : 0 ≤ H := le_trans (by norm_num) (representation.one_le_height hH)
  have hA0 : 0 ≤ A := le_trans (by norm_num) (relation.one_le_height hA)
  change |(C (relation.denominator : ℝ) * representation.error a +
    C (representation.coefficient a removed : ℝ) * relation.error).coeff i| ≤ _
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg relation.denominator)]
  exact add_le_add (mul_le_mul hA.1 hE (abs_nonneg _) hA0)
    (mul_le_mul (hH.2 a removed) hEnew (abs_nonneg _) hH0)

/-- The integer parts keep the original common degree bound through every removal. -/
theorem RowRepresentation.remove_integer_degree {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (representation : RowRepresentation rows order active)
    (relation : RowSubstitution rows order active removed) {d : ℕ}
    (hJ : ∀ a, (representation.integerPart a).natDegree ≤ d) (hJnew : relation.integerPart.natDegree ≤ d)
    (a : κ) : ((representation.remove relation).integerPart a).natDegree ≤ d := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (hJ a)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans hJnew

/-- The real error polynomials keep that same upper degree bound. -/
theorem RowRepresentation.remove_error_degree {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (representation : RowRepresentation rows order active)
    (relation : RowSubstitution rows order active removed) {d : ℕ}
    (hE : ∀ a, (representation.error a).natDegree ≤ d) (hEnew : relation.error.natDegree ≤ d)
    (a : κ) : ((representation.remove relation).error a).natDegree ≤ d := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (hE a)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans hEnew

end
end GelfondSarnak.Transfer.PolynomialRows
