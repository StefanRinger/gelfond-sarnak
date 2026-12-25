module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.RationalReduction

@[expose] public section

/-! Separate the auxiliary clearing degree from the original degree in all
three genuine multibase rational decompositions. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The exact original rational decomposition
permits an auxiliary clearing degree independently of the polynomial degree. -/
theorem RowRepresentation.multibase_small_scalar_auxiliary {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree auxiliaryDegree : ℕ)
    (first second : κ) (z k l c cstar : ℤ) (R Delta Deltastar : ℕ)
    (leading m referenceMultiplier D T target : ℝ) (n : ℤ)
    (hfirst : (rows first).eval (n : ℝ) = leading * m ^ degree)
    (hsecond : (rows second).eval (n : ℝ) = leading * referenceMultiplier ^ degree)
    (hresidue : D / T = (c : ℝ) + (Delta : ℝ) / R)
    (htarget : D / target = (cstar : ℝ) + (Deltastar : ℝ) / R) :
    (z : ℝ) * multibaseSlopeLeading degree leading m referenceMultiplier
      (constraintDenominator auxiliaryDegree representation.denominator) D T target k l -
      representation.originalRationalScalar auxiliaryDegree R
        (twoRowCoefficients first second ((degree : ℤ) * z * k * Delta)
          ((degree : ℤ) * z * l * Deltastar)) n =
      representation.originalRationalScalar auxiliaryDegree 1
        (twoRowCoefficients first second ((degree : ℤ) * z * k * c)
          ((degree : ℤ) * z * l * cstar)) n := by
  rw [representation.originalRationalScalar_two, representation.originalRationalScalar_two,
    hfirst, hsecond]
  unfold multibaseSlopeLeading
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_zero]
  calc
    _ = (constraintDenominator auxiliaryDegree representation.denominator : ℝ) * degree * z *
      ((k : ℝ) * (leading * m ^ degree) * (D / T - (Delta : ℝ) / R) +
        (l : ℝ) * (leading * referenceMultiplier ^ degree) * (D / target - (Deltastar : ℝ) / R)) := by ring
    _ = _ := by rw [hresidue, htarget]; ring

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The exact original rational decomposition
permits an auxiliary clearing degree independently of the polynomial degree. -/
theorem RowRepresentation.multibase_large_scalar_auxiliary {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree auxiliaryDegree : ℕ)
    (first second : κ) (z k l c cstar : ℤ) {R : ℕ} (hR : 1 ≤ R) (Delta Deltastar : ℕ)
    (leading m referenceMultiplier D T target : ℝ) (n : ℤ)
    (hfirst : (rows first).eval (n : ℝ) = leading * m ^ degree)
    (hsecond : (rows second).eval (n : ℝ) = leading * referenceMultiplier ^ degree)
    (hresidue : D / T = (c : ℝ) + (Delta : ℝ) / R)
    (htarget : D / target = (cstar : ℝ) + (Deltastar : ℝ) / R) :
    ((R / Nat.gcd R Delta : ℕ) : ℝ) * ((z : ℝ) * multibaseSlopeLeading degree leading m referenceMultiplier
      (constraintDenominator auxiliaryDegree representation.denominator) D T target k l) -
      representation.originalRationalScalar auxiliaryDegree R
        (twoRowCoefficients second second
          ((degree : ℤ) * z * (R / Nat.gcd R Delta : ℕ) * l * Deltastar) 0) n =
      representation.originalRationalScalar auxiliaryDegree 1
        (twoRowCoefficients first second
          ((degree : ℤ) * z * k * ((R / Nat.gcd R Delta : ℕ) * c + (Delta / Nat.gcd R Delta : ℕ)))
          ((degree : ℤ) * z * (R / Nat.gcd R Delta : ℕ) * l * cstar)) n := by
  rw [representation.originalRationalScalar_two, representation.originalRationalScalar_two,
    hfirst, hsecond]
  unfold multibaseSlopeLeading
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_zero]
  simp only [div_one, zero_div, zero_mul, add_zero]
  have hquot := gcd_residue_real (Delta := Delta) hR
  calc
    _ = (constraintDenominator auxiliaryDegree representation.denominator : ℝ) * degree * z *
      ((k : ℝ) * (leading * m ^ degree) * (((R / Nat.gcd R Delta : ℕ) : ℝ) * (D / T)) +
        ((R / Nat.gcd R Delta : ℕ) : ℝ) * l * (leading * referenceMultiplier ^ degree) *
          (D / target - (Deltastar : ℝ) / R)) := by ring
    _ = _ := by
      rw [hresidue, htarget]
      have hquot' : ((R / Nat.gcd R Delta : ℕ) : ℝ) * ((Delta : ℝ) / R) = (Delta / Nat.gcd R Delta : ℕ) := by
        simpa only [mul_div_assoc] using hquot
      simp only [mul_add, hquot']
      ring

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The exact original rational decomposition
permits an auxiliary clearing degree independently of the polynomial degree. -/
theorem RowRepresentation.multibase_difference_scalar_auxiliary {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree auxiliaryDegree : ℕ)
    (groupRow : κ) (z l position referencePosition cstar : ℤ) (R Deltastar : ℕ)
    (leading m D target : ℝ) (n : ℤ)
    (hrow : (rows groupRow).eval (n : ℝ) = leading * m ^ (degree - 1))
    (htarget : D / target = (cstar : ℝ) + (Deltastar : ℝ) / R) :
    (z : ℝ) * multibaseDifferenceLeading degree leading m position referencePosition
      (constraintDenominator auxiliaryDegree representation.denominator) D target l -
      representation.originalRationalScalar auxiliaryDegree R
        (twoRowCoefficients groupRow groupRow
          (-(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * l * (position - referencePosition) * Deltastar) 0) n =
      representation.originalRationalScalar auxiliaryDegree 1
        (twoRowCoefficients groupRow groupRow
          (-(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * l * (position - referencePosition) * cstar) 0) n := by
  rw [representation.originalRationalScalar_two, representation.originalRationalScalar_two, hrow]
  unfold multibaseDifferenceLeading
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_zero]
  simp only [div_one, zero_div, zero_mul, add_zero]
  calc
    _ = -(constraintDenominator auxiliaryDegree representation.denominator : ℝ) * degree * ((degree - 1 : ℕ) : ℝ) * z * l *
      (position - referencePosition) * (leading * m ^ (degree - 1)) * (D / target - (Deltastar : ℝ) / R) := by ring
    _ = _ := by rw [htarget]; ring

end
end GelfondSarnak.Transfer.PolynomialRows
