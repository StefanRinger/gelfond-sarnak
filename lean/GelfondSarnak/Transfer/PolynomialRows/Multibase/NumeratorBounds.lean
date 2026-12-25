module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.PhaseSizes
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.RationalAuxiliary

@[expose] public section

/-! Actual two-row numerators from the three multibase residue choices.
Only the elementary residue geometry is supplied to these estimates. -/
set_option autoImplicit false
open scoped BigOperators
universe u
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- Paper: b:mb-slopeleading. Both genuine small-residue numerators
and their original integral complements satisfy the exact reconstruction
budgets, uniformly in every signed frequency and original row label. -/
theorem eventually_multibase_small_numerators {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    ∀ᶠ N : ℝ in atTop, ∀ (κ : Type u) [Fintype κ] (first second : κ),
      ∀ (z k l c cstar : ℤ) (R Delta Deltastar : ℕ),
      |(z : ℝ)| ≤ N ^ (10 * testOmega degree lambda separation) →
      |(k : ℝ)| ≤ N ^ (30 * testOmega degree lambda separation ^ 4) →
      |(l : ℝ)| ≤ N ^ (30 * testOmega degree lambda separation ^ 4) →
      |(Delta : ℝ) / R| ≤ N ^ (-(3 * testAlpha degree lambda)) →
      |(Deltastar : ℝ) / R| ≤ N ^ (-(3 * testAlpha degree lambda)) →
      |(c : ℝ)| ≤ N ^ (modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4) →
      |(cstar : ℝ)| ≤ N ^ (modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4) →
      (∑ i, |(twoRowCoefficients first second ((degree : ℤ) * z * k * Delta)
        ((degree : ℤ) * z * l * Deltastar) i : ℝ) / R|) ≤
          2 * N ^ (-(5 * testAlpha degree lambda / 2)) ∧
      ∀ i, |(twoRowCoefficients first second ((degree : ℤ) * z * k * c)
        ((degree : ℤ) * z * l * cstar) i : ℝ)| ≤ N ^ (2 * modulusConstant baseCount degree) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_multibase_rational_phase_size hdegree hlambda hlambda1 hsep (degree : ℝ),
    eventually_multibase_integer_phase_size hdegree baseCount hlambda hlambda1 hsep (degree : ℝ)]
    with N hN hrat hint
  intro κ _ first second z k l c cstar R Delta Deltastar hz hk hl hDelta hDeltastar hc hcstar
  have hfour : 0 ≤ testOmega degree lambda separation ^ 4 := by positivity
  have hlo : N ^ (-(3 * testAlpha degree lambda)) ≤
      N ^ (testOmega degree lambda separation ^ 4 - 3 * testAlpha degree lambda) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have ha : |(((degree : ℤ) * z * k * Delta : ℤ) : ℝ) / R| ≤
      N ^ (-(5 * testAlpha degree lambda / 2)) := by
    convert hrat z k ((Delta : ℝ) / R) hz hk (hDelta.trans hlo) using 1
    congr 1
    push_cast
    ring
  have hb : |(((degree : ℤ) * z * l * Deltastar : ℤ) : ℝ) / R| ≤
      N ^ (-(5 * testAlpha degree lambda / 2)) := by
    convert hrat z l ((Deltastar : ℝ) / R) hz hl (hDeltastar.trans hlo) using 1
    congr 1
    push_cast
    ring
  refine ⟨twoRowCoefficients_multibase_mass first second _ _ R ha hb, ?_⟩
  have hia : 2 * |(((degree : ℤ) * z * k * c : ℤ) : ℝ)| ≤ N ^ (2 * modulusConstant baseCount degree) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using hint z k c hz hk hc
  have hib : 2 * |(((degree : ℤ) * z * l * cstar : ℤ) : ℝ)| ≤ N ^ (2 * modulusConstant baseCount degree) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using hint z l cstar hz hl hcstar
  exact twoRowCoefficients_multibase_height first second _ _ hia hib

/-- Paper: b:mb-slopeleading. The large-residue gcd multiplier is
kept in the genuine rational numerator and in both exact integral
complements. The output is the unchanged original two-row budget. -/
theorem eventually_multibase_large_numerators {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    ∀ᶠ N : ℝ in atTop, ∀ (κ : Type u) [Fintype κ] (first second : κ),
      ∀ (z k l c cstar : ℤ) (R Delta Deltastar : ℕ),
      let w := R / Nat.gcd R Delta
      |(z : ℝ)| ≤ N ^ (10 * testOmega degree lambda separation) →
      |(k : ℝ)| ≤ N ^ (30 * testOmega degree lambda separation ^ 4) →
      |(l : ℝ)| ≤ N ^ (30 * testOmega degree lambda separation ^ 4) →
      |(w : ℝ) * Deltastar / R| ≤
        N ^ (testOmega degree lambda separation ^ 4 - 3 * testAlpha degree lambda) →
      |((w : ℤ) * c + (Delta / Nat.gcd R Delta : ℕ) : ℝ)| ≤
        N ^ (modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4) →
      |(w : ℝ) * cstar| ≤
        N ^ (modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4) →
      (∑ i, |(twoRowCoefficients second second
        ((degree : ℤ) * z * w * l * Deltastar) 0 i : ℝ) / R|) ≤
          2 * N ^ (-(5 * testAlpha degree lambda / 2)) ∧
      ∀ i, |(twoRowCoefficients first second
        ((degree : ℤ) * z * k * ((w : ℤ) * c + (Delta / Nat.gcd R Delta : ℕ)))
        ((degree : ℤ) * z * w * l * cstar) i : ℝ)| ≤ N ^ (2 * modulusConstant baseCount degree) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_multibase_rational_phase_size hdegree hlambda hlambda1 hsep (degree : ℝ),
    eventually_multibase_integer_phase_size hdegree baseCount hlambda hlambda1 hsep (degree : ℝ)]
    with N hN hrat hint
  intro κ _ first second z k l c cstar R Delta Deltastar w hz hk hl hresidue hc hcstar
  have ha : |(((degree : ℤ) * z * w * l * Deltastar : ℤ) : ℝ) / R| ≤
      N ^ (-(5 * testAlpha degree lambda / 2)) := by
    convert hrat z l ((w : ℝ) * Deltastar / R) hz hl hresidue using 1
    congr 1
    push_cast
    ring
  have hb : |((0 : ℤ) : ℝ) / R| ≤ N ^ (-(5 * testAlpha degree lambda / 2)) := by
    simp only [Int.cast_zero, zero_div, abs_zero]
    exact Real.rpow_nonneg (zero_le_one.trans hN) _
  refine ⟨twoRowCoefficients_multibase_mass second second _ _ R ha hb, ?_⟩
  have hia : 2 * |(((degree : ℤ) * z * k * ((w : ℤ) * c + (Delta / Nat.gcd R Delta : ℕ)) : ℤ) : ℝ)| ≤
      N ^ (2 * modulusConstant baseCount degree) := by
    have hc' : |(((w : ℤ) * c + (Delta / Nat.gcd R Delta : ℕ) : ℤ) : ℝ)| ≤
        N ^ (modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4) := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hc
    convert hint z k (((w : ℤ) * c + (Delta / Nat.gcd R Delta : ℕ) : ℤ) : ℝ) hz hk hc' using 1 <;> push_cast <;> ring
  have hib : 2 * |(((degree : ℤ) * z * w * l * cstar : ℤ) : ℝ)| ≤
      N ^ (2 * modulusConstant baseCount degree) := by
    convert hint z l ((w : ℝ) * cstar) hz hl hcstar using 1
    congr 2
    push_cast
    ring
  exact twoRowCoefficients_multibase_height first second _ _ hia hib

/-- Paper: b:mb-slopedifference. The actual position-difference
numerator and its integral complement obey the same original budgets,
including the quadratic case. -/
theorem eventually_multibase_difference_numerators {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    ∀ᶠ N : ℝ in atTop, ∀ (κ : Type u) [Fintype κ] (row : κ),
      ∀ (z l position referencePosition cstar : ℤ) (R Deltastar : ℕ),
      |(z : ℝ)| ≤ N ^ (10 * testOmega degree lambda separation) →
      |(l : ℝ)| ≤ N ^ (30 * testOmega degree lambda separation ^ 4) →
      |((position - referencePosition : ℤ) : ℝ) * Deltastar / R| ≤
        N ^ (testOmega degree lambda separation ^ 4 - 3 * testAlpha degree lambda) →
      |((position - referencePosition : ℤ) : ℝ) * cstar| ≤
        N ^ (modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4) →
      (∑ i, |(twoRowCoefficients row row
        (-(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * l * (position - referencePosition) * Deltastar) 0 i : ℝ) / R|) ≤
          2 * N ^ (-(5 * testAlpha degree lambda / 2)) ∧
      ∀ i, |(twoRowCoefficients row row
        (-(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * l * (position - referencePosition) * cstar) 0 i : ℝ)| ≤
          N ^ (2 * modulusConstant baseCount degree) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_multibase_rational_phase_size hdegree hlambda hlambda1 hsep (-(degree : ℝ) * ((degree - 1 : ℕ) : ℝ)),
    eventually_multibase_integer_phase_size hdegree baseCount hlambda hlambda1 hsep (-(degree : ℝ) * ((degree - 1 : ℕ) : ℝ))]
    with N hN hrat hint
  intro κ _ row z l position referencePosition cstar R Deltastar hz hl hresidue hcstar
  have ha : |((-(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * l * (position - referencePosition) * Deltastar : ℤ) : ℝ) / R| ≤
      N ^ (-(5 * testAlpha degree lambda / 2)) := by
    convert hrat z l (((position - referencePosition : ℤ) : ℝ) * Deltastar / R) hz hl hresidue using 1
    congr 1
    push_cast
    ring
  have hb : |((0 : ℤ) : ℝ) / R| ≤ N ^ (-(5 * testAlpha degree lambda / 2)) := by
    simp only [Int.cast_zero, zero_div, abs_zero]
    exact Real.rpow_nonneg (zero_le_one.trans hN) _
  refine ⟨twoRowCoefficients_multibase_mass row row _ _ R ha hb, ?_⟩
  have hia : 2 * |((-(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * l * (position - referencePosition) * cstar : ℤ) : ℝ)| ≤
      N ^ (2 * modulusConstant baseCount degree) := by
    convert hint z l (((position - referencePosition : ℤ) : ℝ) * cstar) hz hl hcstar using 1
    congr 2
    push_cast
    ring
  have hib : 2 * |((0 : ℤ) : ℝ)| ≤ N ^ (2 * modulusConstant baseCount degree) := by
    simp only [Int.cast_zero, abs_zero, mul_zero]
    exact Real.rpow_nonneg (zero_le_one.trans hN) _
  exact twoRowCoefficients_multibase_height row row _ _ hia hib

end
end GelfondSarnak.Transfer.PolynomialRows
