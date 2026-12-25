module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.LargeCaseAvoidance
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.SmallCaseAvoidance

@[expose] public section

/-! The exact position-difference scalar supplies all genuine weight
avoidance tests after same-group leading cancellation. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- Paper: b:mb-slopedifference, b:sp-scalar. The actual extra
constant row produces the complete lower-slope avoidance test in the
exact cancellation case, including quadratic input. Both coefficient
vectors and the integral relation are constructed from that same row. -/
theorem eventually_multibase_difference_phase_avoidance {κ : Type*} [Fintype κ]
    (degree auxiliaryDegree baseCount B : ℕ)
    (hdegree : 2 ≤ degree) (hauxiliary : 1 ≤ auxiliaryDegree)
    (hB : auxiliaryDegree + 10 ≤ B) (hcard : Fintype.card κ ≤ B)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (homega : rowOmega auxiliaryDegree ≤ testOmega degree lambda separation)
    (hC : modulusConstant baseCount degree ≤ (weightC auxiliaryDegree : ℝ))
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF auxiliaryDegree B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (representation : RowRepresentation rows order active),
      RepresentationControl representation auxiliaryDegree Y ((Y ^ zeta) ^ (rowOmega auxiliaryDegree ^ 4))
        (Y ^ (-40 * auxiliaryDegree * tau)) →
      ∀ (row : κ) (z l position referencePosition cstar : ℤ) (R Deltastar : ℕ),
      1 ≤ R → (R : ℝ) ≤ Y ^ zeta →
      |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * testOmega degree lambda separation) →
      |(l : ℝ)| ≤ (Y ^ zeta) ^ (30 * testOmega degree lambda separation ^ 4) →
      |((position - referencePosition : ℤ) : ℝ) * Deltastar / R| ≤
        (Y ^ zeta) ^ (testOmega degree lambda separation ^ 4 - 3 * testAlpha degree lambda) →
      |((position - referencePosition : ℤ) : ℝ) * cstar| ≤
        (Y ^ zeta) ^ (modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4) →
      ∀ (leading m D target : ℝ) (n : ℤ),
      Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
      (rows row).eval (n : ℝ) = leading * m ^ (degree - 1) →
      D / target = (cstar : ℝ) + (Deltastar : ℝ) / R →
      RowNonresonance (fun v : active => (rows v).eval (n : ℝ))
        ((Y ^ zeta) ^ (weightF auxiliaryDegree B : ℝ)) (Y ^ (-tau)) →
      (Y ^ zeta) ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar auxiliaryDegree R
        (twoRowCoefficients row row
          (-(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * l * (position - referencePosition) * Deltastar) 0) n) →
      LinearRowAvoidance (fun v : active => (rows v).eval (n : ℝ))
        (fun v : active => linearConstraintMultiplier auxiliaryDegree representation.denominator (order v))
        ((Y ^ zeta) ^ (40 * (weightG auxiliaryDegree B : ℝ)))
        ((z : ℝ) * multibaseDifferenceLeading degree leading m position referencePosition
          (constraintDenominator auxiliaryDegree representation.denominator) D target l)
        (Y ^ (-(3 * tau / 2))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_multibase_actual_scalar_avoidance (κ := κ) degree auxiliaryDegree baseCount B
      hdegree hauxiliary hB hcard hlambda hlambda1 hsep homega hC htau hzeta hsmall,
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_multibase_difference_numerators hdegree baseCount hlambda hlambda1 hsep)]
    with Y hY havoid hnumerators
  intro rows order active representation control row z l position referencePosition cstar R Deltastar hR hRheight
    hz hl hresidue hcstar leading m D target n hnLow hnHigh hrow htarget tests hscalar
  have hnum := hnumerators κ row z l position referencePosition cstar R Deltastar hz hl hresidue hcstar
  have hrelation := representation.multibase_difference_scalar_auxiliary degree auxiliaryDegree row
    z l position referencePosition cstar R Deltastar leading m D target n hrow htarget
  exact havoid rows order active representation control R 1 hR hRheight
    (by simpa only [Nat.cast_one] using Real.one_le_rpow hY hzeta.le)
    _ _ hnum.1 hnum.2 n hnLow hnHigh tests hscalar _ (by simpa only [Nat.cast_one, one_mul] using hrelation)

end
end GelfondSarnak.Transfer.PolynomialRows
