module

public import GelfondSarnak.Transfer.PolynomialRows.OneRemoval

@[expose] public section

/-! Simultaneous identities for all original rows through each exact elimination. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The identities retain a single positive common denominator, untouched
surviving original rows, and separate integer and error polynomials. -/
structure RowRepresentation {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ) where
  denominator : ℕ
  denominator_pos : 1 ≤ denominator
  coefficient : κ → κ → ℤ
  coefficient_supported : ∀ a v, v ∉ active → coefficient a v = 0
  coefficient_ordered : ∀ a v, order v < order a → coefficient a v = 0
  integerPart : κ → ℤ[X]
  error : κ → ℝ[X]
  identity : ∀ a, C (denominator : ℝ) * rows a =
    (∑ v, C (coefficient a v : ℝ) * rows v) +
      (integerPart a).map (Int.castRingHom ℝ) + error a

/-- The original rows start with denominator one, identity coefficient
matrix, and exactly zero integer parts and errors. -/
def RowRepresentation.initial {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) : RowRepresentation rows order Finset.univ where
  denominator := 1
  denominator_pos := by omega
  coefficient := fun a v => if v = a then 1 else 0
  coefficient_supported := by simp
  coefficient_ordered := by
    intro a v hv
    have hne : v ≠ a := by intro h; simpa [h] using hv
    simp [hne]
  integerPart := fun _ => 0
  error := fun _ => 0
  identity := by intro a; simp

/-- Removing an already integral original row has unit denominator and zero error. -/
def integralRowSubstitution {κ : Type*} [Fintype κ]
    (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ) (removed : κ)
    (J : ℤ[X]) (hJ : rows removed = J.map (Int.castRingHom ℝ)) :
    RowSubstitution rows order active removed where
  denominator := 1
  denominator_pos := by omega
  coefficient := fun _ => 0
  coefficient_supported := by simp
  coefficient_ordered := by simp
  integerPart := J
  error := 0
  identity := by simp [hJ]

/-- The exact coefficient update multiplies old identities by the new
positive denominator and substitutes the single removed original row. -/
def updatedCoefficient {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (representation : RowRepresentation rows order active)
    (relation : RowSubstitution rows order active removed) (a v : κ) : ℤ :=
  if v = removed then 0 else
    (relation.denominator : ℤ) * representation.coefficient a v +
      representation.coefficient a removed * relation.coefficient v

/-- Exact polynomial identity for the entire updated row matrix. -/
theorem updatedCoefficient_sum {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (representation : RowRepresentation rows order active)
    (relation : RowSubstitution rows order active removed) (a : κ) :
    (∑ v, C (updatedCoefficient representation relation a v : ℝ) * rows v) =
      C (relation.denominator : ℝ) * (∑ v, C (representation.coefficient a v : ℝ) * rows v) +
      C (representation.coefficient a removed : ℝ) * (∑ v, C (relation.coefficient v : ℝ) * rows v) -
      C (relation.denominator : ℝ) * C (representation.coefficient a removed : ℝ) * rows removed := by
  calc
    _ = ∑ v, (C (relation.denominator : ℝ) * (C (representation.coefficient a v : ℝ) * rows v) +
        C (representation.coefficient a removed : ℝ) * (C (relation.coefficient v : ℝ) * rows v) -
        if v = removed then C (relation.denominator : ℝ) * C (representation.coefficient a removed : ℝ) * rows removed else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = removed
      · subst v
        simp [updatedCoefficient, relation.coefficient_removed]
        ring
      · simp only [updatedCoefficient, if_neg hv, Int.cast_add, Int.cast_mul, Int.cast_natCast, C_add, C_mul]
        ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp

/-- Paper: b:sp-rows.
A real removal step updates all original identities with the same positive
common denominator and preserves both surviving support and order. -/
def RowRepresentation.remove {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ} {removed : κ}
    (representation : RowRepresentation rows order active)
    (relation : RowSubstitution rows order active removed) :
    RowRepresentation rows order (active.erase removed) where
  denominator := relation.denominator * representation.denominator
  denominator_pos := Nat.mul_pos (by have := relation.denominator_pos; omega)
    (by have := representation.denominator_pos; omega)
  coefficient := updatedCoefficient representation relation
  coefficient_supported := by
    intro a v hv
    by_cases hvr : v = removed
    · simp [updatedCoefficient, hvr]
    · have hnot : v ∉ active := by
        intro h
        exact hv (Finset.mem_erase.mpr ⟨hvr, h⟩)
      simp [updatedCoefficient, representation.coefficient_supported a v hnot,
        relation.coefficient_supported v hv]
  coefficient_ordered := by
    intro a v hv
    have hzero := representation.coefficient_ordered a v hv
    by_cases hvr : v = removed
    · simp [updatedCoefficient, hvr]
    · by_cases horder : order removed < order a
      · simp [updatedCoefficient, hzero, representation.coefficient_ordered a removed horder]
      · have hvremoved : order v < order removed := by omega
        simp [updatedCoefficient, hzero, relation.coefficient_ordered v hvremoved]
  integerPart := fun a => C (relation.denominator : ℤ) * representation.integerPart a +
    C (representation.coefficient a removed) * relation.integerPart
  error := fun a => C (relation.denominator : ℝ) * representation.error a +
    C (representation.coefficient a removed : ℝ) * relation.error
  identity := by
    intro a
    rw [updatedCoefficient_sum, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C]
    simp only [Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul, C_mul]
    have hfirst := congrArg (fun P : ℝ[X] => C (relation.denominator : ℝ) * P) (representation.identity a)
    have hsecond := congrArg (fun P : ℝ[X] => C (representation.coefficient a removed : ℝ) * P) relation.identity
    linear_combination hfirst + hsecond

end
end GelfondSarnak.Transfer.PolynomialRows
