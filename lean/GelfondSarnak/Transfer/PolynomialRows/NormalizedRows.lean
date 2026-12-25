module

public import GelfondSarnak.Transfer.PolynomialRows.OriginalRows

@[expose] public section

/-! Exact integer identities after normalizing each surviving row by its assigned denominator power.
-/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Paper: b:sp-avoid. The surviving row divided by its own order power. -/
def normalizedRow {κ : Type*} (rows : κ → ℝ[X]) (order : κ → ℕ) (denominator : ℕ) (a : κ) : ℝ[X] :=
  C (((denominator : ℝ) ^ order a)⁻¹) * rows a

/-- The integer coefficient occurring after the common original identity is rescaled. -/
def rescaledCoefficient (denominator fromOrder toOrder : ℕ) (coefficient : ℤ) : ℤ :=
  coefficient * (denominator : ℤ) ^ (toOrder - (fromOrder + 1))

/-- Divided differentiation commutes with the constant row normalization. -/
theorem hasseDeriv_C_mul (a : ℝ) (P : ℝ[X]) (l : ℕ) :
    hasseDeriv l (C a * P) = C a * hasseDeriv l P := by
  rw [← smul_eq_C_mul, (hasseDeriv l).map_smul, smul_eq_C_mul]

/-- The denominator exponents cancel exactly in every retained higher-order coefficient. -/
theorem rescaledCoefficient_cancel {denominator fromOrder toOrder : ℕ}
    (hdenominator : 1 ≤ denominator) (horder : fromOrder + 1 ≤ toOrder) (coefficient : ℤ) :
    (rescaledCoefficient denominator fromOrder toOrder coefficient : ℝ) *
      ((denominator : ℝ) ^ toOrder)⁻¹ =
        ((denominator : ℝ) ^ (fromOrder + 1))⁻¹ * coefficient := by
  have hd : (denominator : ℝ) ≠ 0 := by exact_mod_cast (show denominator ≠ 0 by omega)
  have hp : (denominator : ℝ) ^ toOrder =
      (denominator : ℝ) ^ (toOrder - (fromOrder + 1)) * (denominator : ℝ) ^ (fromOrder + 1) := by
    rw [← pow_add, Nat.sub_add_cancel horder]
  simp only [rescaledCoefficient, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [hp]
  field_simp

/-- One denominator factor in an original row identity is canceled exactly. -/
theorem normalization_denominator_cancel {denominator : ℕ} (hdenominator : 1 ≤ denominator) (j : ℕ) :
    ((denominator : ℝ) ^ (j + 1))⁻¹ * denominator = ((denominator : ℝ) ^ j)⁻¹ := by
  have hd : (denominator : ℝ) ≠ 0 := by exact_mod_cast (show denominator ≠ 0 by omega)
  rw [pow_succ]
  field_simp

/-- Paper: b:sp-rows, b:sp-avoid.
Each exact original identity induces an exact identity in normalized
surviving rows. The new coefficients remain integers because only higher
orders can participate. -/
theorem RowRepresentation.normalized_identity {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (a : κ) (j : ℕ)
    (horder : j + 1 ≤ order a) :
    C (((representation.denominator : ℝ) ^ j)⁻¹) * rows a =
      (∑ v, C (rescaledCoefficient representation.denominator j (order v)
        (representation.coefficient a v) : ℝ) * normalizedRow rows order representation.denominator v) +
      C (((representation.denominator : ℝ) ^ (j + 1))⁻¹) * (representation.integerPart a).map (Int.castRingHom ℝ) +
      C (((representation.denominator : ℝ) ^ (j + 1))⁻¹) * representation.error a := by
  let factor := ((representation.denominator : ℝ) ^ (j + 1))⁻¹
  have hsum : (∑ v, C (rescaledCoefficient representation.denominator j (order v)
      (representation.coefficient a v) : ℝ) * normalizedRow rows order representation.denominator v) =
      C factor * ∑ v, C (representation.coefficient a v : ℝ) * rows v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : j + 1 ≤ order v
    · unfold normalizedRow
      rw [← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
      congr 1
      exact congrArg C (rescaledCoefficient_cancel representation.denominator_pos hv _)
    · have hzero := representation.coefficient_ordered a v (by omega)
      simp [rescaledCoefficient, hzero]
  rw [hsum]
  have hh := congrArg (fun P : ℝ[X] => C factor * P) (representation.identity a)
  have hleft : C factor * (C (representation.denominator : ℝ) * rows a) =
      C (((representation.denominator : ℝ) ^ j)⁻¹) * rows a := by
    rw [← mul_assoc, ← C_mul]
    congr 1
    exact congrArg C (normalization_denominator_cancel representation.denominator_pos j)
  rw [hleft] at hh
  simpa only [mul_add] using hh

/-- Paper: b:sp-avoid.
A positive divided derivative of a normalized original row has exactly
the integer normalized-row combination supplied by the higher original
identity, together with the rational and error parts. -/
theorem RowRepresentation.normalized_derivative_identity {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (v a : κ) (l c : ℕ)
    (hl : 1 ≤ l) (horder : order a = order v + l)
    (hderivative : hasseDeriv l (rows v) = C (c : ℝ) * rows a) :
    hasseDeriv l (normalizedRow rows order representation.denominator v) =
      C (c : ℝ) *
        ((∑ w, C (rescaledCoefficient representation.denominator (order v) (order w)
          (representation.coefficient a w) : ℝ) * normalizedRow rows order representation.denominator w) +
        C (((representation.denominator : ℝ) ^ (order v + 1))⁻¹) *
          (representation.integerPart a).map (Int.castRingHom ℝ) +
        C (((representation.denominator : ℝ) ^ (order v + 1))⁻¹) * representation.error a) := by
  unfold normalizedRow
  rw [hasseDeriv_C_mul, hderivative]
  have hh := representation.normalized_identity a (order v) (by omega)
  unfold normalizedRow at hh
  rw [← hh]
  ring

end
end GelfondSarnak.Transfer.PolynomialRows
