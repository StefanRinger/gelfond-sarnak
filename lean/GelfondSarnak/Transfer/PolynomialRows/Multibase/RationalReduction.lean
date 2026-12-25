module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.Phases

@[expose] public section

/-! The three rational choices in the multibase lower-test argument are
exact combinations of the unchanged original constant rows. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Paper: b:mb-slopeleading.
The gcd choice is a positive integer no larger than the original common
return modulus, and clears the first rational residue exactly. -/
theorem gcd_residue_multiplier {R Delta : ℕ} (hR : 1 ≤ R) :
    1 ≤ R / Nat.gcd R Delta ∧ R / Nat.gcd R Delta ≤ R ∧
      (R / Nat.gcd R Delta) * Delta = R * (Delta / Nat.gcd R Delta) := by
  have hg : 0 < Nat.gcd R Delta := Nat.gcd_pos_of_pos_left Delta (by omega)
  have hdiv := Nat.gcd_dvd_left R Delta
  have hdiv' := Nat.gcd_dvd_right R Delta
  have hRprod := Nat.div_mul_cancel hdiv
  have hDprod := Nat.div_mul_cancel hdiv'
  refine ⟨?_, Nat.div_le_self _ _, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hg
  · calc
      _ = (R / Nat.gcd R Delta) * ((Delta / Nat.gcd R Delta) * Nat.gcd R Delta) := by rw [hDprod]
      _ = ((R / Nat.gcd R Delta) * Nat.gcd R Delta) * (Delta / Nat.gcd R Delta) := by ring
      _ = _ := by rw [hRprod]

/-- The gcd-cleared residue is also the exact quotient over the reals. -/
theorem gcd_residue_real {R Delta : ℕ} (hR : 1 ≤ R) :
    ((R / Nat.gcd R Delta : ℕ) : ℝ) * Delta / R = (Delta / Nat.gcd R Delta : ℕ) := by
  have h := (gcd_residue_multiplier (Delta := Delta) hR).2.2
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have heq : ((R / Nat.gcd R Delta : ℕ) : ℝ) * Delta = (R : ℝ) * (Delta / Nat.gcd R Delta : ℕ) := by
    exact_mod_cast h
  rw [heq]
  field_simp

/-- Paper: b:mb-slopeleading.
The small-residue choice has the two rational coefficients in the paper
and an explicitly constructed integral two-row remainder. -/
theorem RowRepresentation.multibase_small_scalar {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ)
    (first second : κ) (z k l c cstar : ℤ) (R Delta Deltastar : ℕ)
    (leading m referenceMultiplier D T target : ℝ) (n : ℤ)
    (hfirst : (rows first).eval (n : ℝ) = leading * m ^ degree)
    (hsecond : (rows second).eval (n : ℝ) = leading * referenceMultiplier ^ degree)
    (hresidue : D / T = (c : ℝ) + (Delta : ℝ) / R)
    (htarget : D / target = (cstar : ℝ) + (Deltastar : ℝ) / R) :
    (z : ℝ) * multibaseSlopeLeading degree leading m referenceMultiplier
      (constraintDenominator degree representation.denominator) D T target k l -
      representation.originalRationalScalar degree R
        (twoRowCoefficients first second ((degree : ℤ) * z * k * Delta)
          ((degree : ℤ) * z * l * Deltastar)) n =
      representation.originalRationalScalar degree 1
        (twoRowCoefficients first second ((degree : ℤ) * z * k * c)
          ((degree : ℤ) * z * l * cstar)) n := by
  rw [representation.originalRationalScalar_two, representation.originalRationalScalar_two,
    hfirst, hsecond]
  unfold multibaseSlopeLeading
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_zero]
  calc
    _ = (constraintDenominator degree representation.denominator : ℝ) * degree * z *
      ((k : ℝ) * (leading * m ^ degree) * (D / T - (Delta : ℝ) / R) +
        (l : ℝ) * (leading * referenceMultiplier ^ degree) * (D / target - (Deltastar : ℝ) / R)) := by ring
    _ = _ := by rw [hresidue, htarget]; ring

/-- Paper: b:mb-slopeleading.
The large-residue choice removes the first rational term using the actual
gcd multiplier. The resulting integer coefficients remain explicit. -/
theorem RowRepresentation.multibase_large_scalar {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ)
    (first second : κ) (z k l c cstar : ℤ) {R : ℕ} (hR : 1 ≤ R) (Delta Deltastar : ℕ)
    (leading m referenceMultiplier D T target : ℝ) (n : ℤ)
    (hfirst : (rows first).eval (n : ℝ) = leading * m ^ degree)
    (hsecond : (rows second).eval (n : ℝ) = leading * referenceMultiplier ^ degree)
    (hresidue : D / T = (c : ℝ) + (Delta : ℝ) / R)
    (htarget : D / target = (cstar : ℝ) + (Deltastar : ℝ) / R) :
    ((R / Nat.gcd R Delta : ℕ) : ℝ) * ((z : ℝ) * multibaseSlopeLeading degree leading m referenceMultiplier
      (constraintDenominator degree representation.denominator) D T target k l) -
      representation.originalRationalScalar degree R
        (twoRowCoefficients second second
          ((degree : ℤ) * z * (R / Nat.gcd R Delta : ℕ) * l * Deltastar) 0) n =
      representation.originalRationalScalar degree 1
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
    _ = (constraintDenominator degree representation.denominator : ℝ) * degree * z *
      ((k : ℝ) * (leading * m ^ degree) * (((R / Nat.gcd R Delta : ℕ) : ℝ) * (D / T)) +
        ((R / Nat.gcd R Delta : ℕ) : ℝ) * l * (leading * referenceMultiplier ^ degree) *
          (D / target - (Deltastar : ℝ) / R)) := by ring
    _ = _ := by
      rw [hresidue, htarget]
      have hquot' : ((R / Nat.gcd R Delta : ℕ) : ℝ) * ((Delta : ℝ) / R) = (Delta / Nat.gcd R Delta : ℕ) := by
        simpa only [mul_div_assoc] using hquot
      simp only [mul_add, hquot']
      ring

/-- Paper: b:mb-slopedifference.
The cancellation scalar uses precisely the additional original constant
row of order `s`, and its integral complement uses the same label. -/
theorem RowRepresentation.multibase_difference_scalar {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree : ℕ)
    (groupRow : κ) (z l position referencePosition cstar : ℤ) (R Deltastar : ℕ)
    (leading m D target : ℝ) (n : ℤ)
    (hrow : (rows groupRow).eval (n : ℝ) = leading * m ^ (degree - 1))
    (htarget : D / target = (cstar : ℝ) + (Deltastar : ℝ) / R) :
    (z : ℝ) * multibaseDifferenceLeading degree leading m position referencePosition
      (constraintDenominator degree representation.denominator) D target l -
      representation.originalRationalScalar degree R
        (twoRowCoefficients groupRow groupRow
          (-(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * l * (position - referencePosition) * Deltastar) 0) n =
      representation.originalRationalScalar degree 1
        (twoRowCoefficients groupRow groupRow
          (-(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * l * (position - referencePosition) * cstar) 0) n := by
  rw [representation.originalRationalScalar_two, representation.originalRationalScalar_two, hrow]
  unfold multibaseDifferenceLeading
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_zero]
  simp only [div_one, zero_div, zero_mul, add_zero]
  calc
    _ = -(constraintDenominator degree representation.denominator : ℝ) * degree * ((degree - 1 : ℕ) : ℝ) * z * l *
      (position - referencePosition) * (leading * m ^ (degree - 1)) * (D / target - (Deltastar : ℝ) / R) := by ring
    _ = _ := by rw [htarget]; ring

end
end GelfondSarnak.Transfer.PolynomialRows
