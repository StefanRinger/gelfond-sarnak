module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.SelectedCaseAvoidance
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ScalarForms

@[expose] public section

/-! Fixed original group labels select the scalar counting family before
the second multiplier is sampled. Off the original diagonal this agrees
exactly with the actual polynomial leading-phase selection. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- Cancellation decided from the original group label and the exact
rational test, before the second multiplier has been chosen. -/
def staticSlopeCancellation {Label : Type*} {H Q : ℕ} (sameGroup : Label → Bool)
    (modulus : Label → ℕ → ℝ) (target : ℝ) (i : LowerTestIndex Label H Q) : Prop :=
  sameGroup i.label = true ∧
    (i.frequency : ℝ) / modulus i.label i.height + (i.targetFrequency : ℝ) / target = 0

/-- The actual scalar monomial degree in the fixed original family. -/
def staticScalarOrder {Label : Type*} {H Q : ℕ} (degree : ℕ) (sameGroup : Label → Bool)
    (modulus : Label → ℕ → ℝ) (target : ℝ) (i : LowerTestIndex Label H Q) : ℕ :=
  if staticSlopeCancellation sameGroup modulus target i then degree - 1 else degree

/-- Whether both counted scalar contributions use the second original multiplier. -/
def staticScalarSameGroup {Label : Type*} {H Q : ℕ} (sameGroup : Label → Bool)
    (modulus : Label → ℕ → ℝ) (target N rho : ℝ) (Delta : Label → ℕ → ℕ)
    (i : LowerTestIndex Label H Q) : Bool :=
  if staticSlopeCancellation sameGroup modulus target i then true
  else if (Delta i.label i.height : ℝ) ≤ N ^ (rho / 2) then sameGroup i.label else true

/-- The first genuine integer numerator, with all three original scalar alternatives. -/
def staticScalarLeft {Label : Type*} {H Q : ℕ} (degree : ℕ) (sameGroup : Label → Bool)
    (position : Label → ℤ) (reference : Label) (modulus : Label → ℕ → ℝ)
    (target N rho : ℝ) (R Deltastar : ℕ) (Delta : Label → ℕ → ℕ)
    (i : LowerTestIndex Label H Q) (z : ℤ) : ℤ :=
  if staticSlopeCancellation sameGroup modulus target i then
    -(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * i.targetFrequency *
      (position i.label - position reference) * Deltastar
  else if (Delta i.label i.height : ℝ) ≤ N ^ (rho / 2) then
    (degree : ℤ) * z * i.frequency * Delta i.label i.height
  else (degree : ℤ) * z * (R / Nat.gcd R (Delta i.label i.height) : ℕ) *
    i.targetFrequency * Deltastar

/-- The second genuine integer numerator, present precisely in the small mixed case. -/
def staticScalarRight {Label : Type*} {H Q : ℕ} (degree : ℕ) (sameGroup : Label → Bool)
    (modulus : Label → ℕ → ℝ) (target N rho : ℝ) (Deltastar : ℕ)
    (Delta : Label → ℕ → ℕ) (i : LowerTestIndex Label H Q) (z : ℤ) : ℤ :=
  if staticSlopeCancellation sameGroup modulus target i then 0
  else if (Delta i.label i.height : ℝ) ≤ N ^ (rho / 2) then
    (degree : ℤ) * z * i.targetFrequency * Deltastar else 0

/-- The scalar degree is always positive and never exceeds the actual input degree. -/
theorem staticScalarOrder_bounds {Label : Type*} {H Q degree : ℕ} (hdegree : 2 ≤ degree)
    (sameGroup : Label → Bool) (modulus : Label → ℕ → ℝ) (target : ℝ)
    (i : LowerTestIndex Label H Q) :
    1 ≤ staticScalarOrder degree sameGroup modulus target i ∧
      staticScalarOrder degree sameGroup modulus target i ≤ degree := by
  unfold staticScalarOrder
  split_ifs <;> omega

/-- Off the original multiplier diagonal, value equality is exactly
original-group equality. No sampled pair determines the counting family. -/
theorem lowerSlopeCancellation_iff_static {Label : Type*} {H Q : ℕ}
    (sameGroup : Label → Bool) (multiplier : Label → ℝ) (reference : Label)
    (modulus : Label → ℕ → ℝ) (target first second : ℝ) (hdiag : first ≠ second)
    (hreference : sameGroup reference = true)
    (hmultiplier : ∀ a, multiplier a = if sameGroup a then second else first)
    (i : LowerTestIndex Label H Q) :
    lowerSlopeCancellation multiplier modulus reference target i ↔
      staticSlopeCancellation sameGroup modulus target i := by
  have href : multiplier reference = second := by rw [hmultiplier, hreference]; rfl
  have heq : multiplier i.label = multiplier reference ↔ sameGroup i.label = true := by
    rw [hmultiplier, href]
    cases hs : sameGroup i.label <;> simp only [hs, Bool.false_eq_true, if_false, if_true,
      hdiag, false_iff, true_iff]
  exact and_congr_left (fun _ => heq)

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The actual scalar
chosen from the selected original row identities is exactly the member of
the fixed two-term counting family, including its genuine clearing factor.
Only the original multiplier diagonal is excluded. -/
theorem RowRepresentation.selectedScalar_eq_staticTwoTerm {κ Label : Type*} [Fintype κ]
    {H Q : ℕ} {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree auxiliaryDegree : ℕ)
    (sameGroup : Label → Bool) (multiplier : Label → ℝ) (position : Label → ℤ)
    (reference : Label) (modulus : Label → ℕ → ℝ) (target N rho leading first second : ℝ)
    (rowLabel : Label → κ) (differenceRow : κ) (R Deltastar : ℕ)
    (Delta : Label → ℕ → ℕ) (n : ℤ) (i : LowerTestIndex Label H Q) (z : ℤ)
    (hdiag : first ≠ second) (hreference : sameGroup reference = true)
    (hmultiplier : ∀ a, multiplier a = if sameGroup a then second else first)
    (hrows : ∀ a, (rows (rowLabel a)).eval (n : ℝ) = leading * multiplier a ^ degree)
    (hdifference : (rows differenceRow).eval (n : ℝ) = leading * multiplier reference ^ (degree - 1)) :
    representation.originalRationalScalar auxiliaryDegree R
      (selectedScalarCoefficients degree multiplier position modulus reference target N rho
        rowLabel differenceRow R Deltastar Delta i z) n =
      twoTermScalar (staticScalarSameGroup sameGroup modulus target N rho Delta i)
        (staticScalarLeft degree sameGroup position reference modulus target N rho R Deltastar Delta i z)
        (staticScalarRight degree sameGroup modulus target N rho Deltastar Delta i z)
        R (constraintDenominator auxiliaryDegree representation.denominator) leading first second
        (staticScalarOrder degree sameGroup modulus target i) := by
  have href : multiplier reference = second := by rw [hmultiplier, hreference]; rfl
  have heq := lowerSlopeCancellation_iff_static sameGroup multiplier reference modulus target
    first second hdiag hreference hmultiplier i
  by_cases hc : staticSlopeCancellation sameGroup modulus target i
  · have hc' := heq.mpr hc
    simp only [selectedScalarCoefficients, if_pos hc', staticScalarSameGroup, staticScalarLeft,
      staticScalarRight, staticScalarOrder, if_pos hc]
    rw [representation.originalRationalScalar_two, hdifference, href]
    simp only [twoTermScalar, if_true, Int.cast_zero, zero_div, zero_mul, add_zero]
    ring
  · have hc' := mt heq.mp hc
    simp only [selectedScalarCoefficients, if_neg hc', staticScalarSameGroup, staticScalarLeft,
      staticScalarRight, staticScalarOrder, if_neg hc]
    by_cases hsmall : (Delta i.label i.height : ℝ) ≤ N ^ (rho / 2)
    · simp only [if_pos hsmall]
      rw [representation.originalRationalScalar_two, hrows i.label, hrows reference, href, hmultiplier i.label]
      unfold twoTermScalar
      ring
    · simp only [if_neg hsmall]
      rw [representation.originalRationalScalar_two, hrows reference, href]
      simp only [twoTermScalar, if_true, Int.cast_zero, zero_div, zero_mul, add_zero]
      ring

end
end GelfondSarnak.Transfer.PolynomialRows
