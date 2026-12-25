module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticScalarBounds

@[expose] public section

/-! One original scalar bad event for the three actual numerator branches,
formed before choosing any row representation or clearing factor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
universe u v
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- The literal original scalar exclusion. It includes every actual lower
test, every allowed clearing factor and every signed Fourier multiplier. -/
def staticScalarBad {Label : Type*} [Fintype Label] (degree H Q : ℕ)
    (N omega rho : ℝ) (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (sameGroup : Label → Bool) (position : Label → ℤ) (reference : Label)
    (modulus : Label → ℕ → ℝ) (target : ℝ) (R Deltastar : ℕ)
    (Delta : Label → ℕ → ℕ) (leading first second : ℝ) : Prop :=
  ∃ j : ScalarExpandedIndex ↥(lowerTestFamily H Q lowerHeight near)
      ⌊N ^ (omega ^ 3)⌋₊ ⌊N ^ (10 * omega)⌋₊,
    referenceScalarNumerator (staticScalarSameGroup sameGroup modulus target N rho Delta j.1.val)
      (staticScalarLeft degree sameGroup position reference modulus target N rho R Deltastar Delta
        j.1.val (scalarIndexFrequency j.2.2))
      (staticScalarRight degree sameGroup modulus target N rho Deltastar Delta
        j.1.val (scalarIndexFrequency j.2.2)) ≠ 0 ∧
    circleNorm (twoTermScalar (staticScalarSameGroup sameGroup modulus target N rho Delta j.1.val)
      (staticScalarLeft degree sameGroup position reference modulus target N rho R Deltastar Delta
        j.1.val (scalarIndexFrequency j.2.2))
      (staticScalarRight degree sameGroup modulus target N rho Deltastar Delta
        j.1.val (scalarIndexFrequency j.2.2)) R (j.2.1.val + 1) leading first second
      (staticScalarOrder degree sameGroup modulus target j.1.val)) < N ^ (-2 : ℝ)

/-- Every finite signed scalar index obeys its original real frequency cap. -/
theorem scalarIndexFrequency_real_bound {N omega : ℝ} (hN : 0 ≤ N)
    (i : Fin (2 * ⌊N ^ (10 * omega)⌋₊ + 1)) :
    |(scalarIndexFrequency i : ℝ)| ≤ N ^ (10 * omega) := by
  have hi : |scalarIndexFrequency i| ≤ (⌊N ^ (10 * omega)⌋₊ : ℕ) := by
    unfold scalarIndexFrequency
    rw [abs_le]
    constructor <;> omega
  exact (by exact_mod_cast hi : |(scalarIndexFrequency i : ℝ)| ≤
    (⌊N ^ (10 * omega)⌋₊ : ℝ)).trans (Nat.floor_le (Real.rpow_nonneg hN _))

set_option maxHeartbeats 600000 in
/-- Paper: b:sp-scalar. Outside the single original scalar event,
the actual selected row scalar is separated for every subsequently chosen
row representation and every allowed genuine clearing factor. Nonzero
original numerators are kept as the explicit algebraic side condition. -/
theorem RowRepresentation.selectedScalar_good_of_staticGood {κ Label : Type*}
    [Fintype κ] [Fintype Label] {H Q degree auxiliaryDegree : ℕ}
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active)
    (N omega rho : ℝ) (hN : 0 ≤ N) (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
    (sameGroup : Label → Bool) (multiplier : Label → ℝ) (position : Label → ℤ)
    (reference : Label) (modulus : Label → ℕ → ℝ) (target leading first second : ℝ)
    (rowLabel : Label → κ) (differenceRow : κ) (R Deltastar : ℕ)
    (Delta : Label → ℕ → ℕ) (n : ℤ)
    (hdiag : first ≠ second) (hreference : sameGroup reference = true)
    (hmultiplier : ∀ a, multiplier a = if sameGroup a then second else first)
    (hrows : ∀ a, (rows (rowLabel a)).eval (n : ℝ) = leading * multiplier a ^ degree)
    (hdifference : (rows differenceRow).eval (n : ℝ) = leading * multiplier reference ^ (degree - 1))
    (hclearing : 1 ≤ constraintDenominator auxiliaryDegree representation.denominator)
    (hclearingSize : (constraintDenominator auxiliaryDegree representation.denominator : ℝ) ≤ N ^ (omega ^ 3))
    (hgood : ¬ staticScalarBad degree H Q N omega rho lowerHeight near sameGroup position reference
      modulus target R Deltastar Delta leading first second)
    (i : lowerTestFamily H Q lowerHeight near) (z : ℤ)
    (hz : |(z : ℝ)| ≤ N ^ (10 * omega))
    (hnonzero : referenceScalarNumerator (staticScalarSameGroup sameGroup modulus target N rho Delta i.val)
      (staticScalarLeft degree sameGroup position reference modulus target N rho R Deltastar Delta i.val z)
      (staticScalarRight degree sameGroup modulus target N rho Deltastar Delta i.val z) ≠ 0) :
    N ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar auxiliaryDegree R
      (selectedScalarCoefficients degree multiplier position modulus reference target N rho
        rowLabel differenceRow R Deltastar Delta i.val z) n) := by
  have hb : constraintDenominator auxiliaryDegree representation.denominator ≤ ⌊N ^ (omega ^ 3)⌋₊ :=
    (Nat.le_floor_iff (Real.rpow_nonneg hN _)).mpr hclearingSize
  obtain ⟨b, hbval⟩ := exists_scalar_clearing_index hclearing hb
  have hzNat : z.natAbs ≤ ⌊N ^ (10 * omega)⌋₊ := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg hN _)).mpr
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hz
  have hzInt : |z| ≤ (⌊N ^ (10 * omega)⌋₊ : ℕ) := by
    have hh : (z.natAbs : ℤ) ≤ (⌊N ^ (10 * omega)⌋₊ : ℕ) := by exact_mod_cast hzNat
    simpa only [Int.natCast_natAbs] using hh
  obtain ⟨f, hf⟩ := exists_scalar_frequency_index z hzInt
  apply le_of_not_gt
  intro hbad
  apply hgood
  refine ⟨⟨i, b, f⟩, ?_, ?_⟩
  · simpa only [hf] using hnonzero
  · rw [hf, hbval]
    rw [← representation.selectedScalar_eq_staticTwoTerm degree auxiliaryDegree sameGroup multiplier
      position reference modulus target N rho leading first second rowLabel differenceRow R Deltastar
      Delta n i.val z hdiag hreference hmultiplier hrows hdifference]
    exact hbad

end
end GelfondSarnak.Transfer.PolynomialRows
