module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.IntegralFactors

@[expose] public section

/-! The genuine large-residue scalar gives the actual lower-slope
avoidance tests, with no free reconstruction coefficient vectors. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- Paper: b:mb-slopeleading, b:sp-scalar. In the actual large
residue case, the two original constant rows and their exact residues
imply every lower-slope linear-avoidance test. All rational and integral
coefficients are constructed explicitly here; no coefficient-vector
assumption or auxiliary scalar relation is left. -/
theorem eventually_multibase_large_phase_avoidance {κ : Type*} [Fintype κ]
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
      ∀ (first second : κ) (z k l c cstar : ℤ) (R Delta Deltastar : ℕ),
      let w := R / Nat.gcd R Delta
      1 ≤ R → (R : ℝ) ≤ Y ^ zeta →
      |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * testOmega degree lambda separation) →
      |(k : ℝ)| ≤ (Y ^ zeta) ^ (30 * testOmega degree lambda separation ^ 4) →
      |(l : ℝ)| ≤ (Y ^ zeta) ^ (30 * testOmega degree lambda separation ^ 4) →
      |(w : ℝ) * Deltastar / R| ≤
        (Y ^ zeta) ^ (testOmega degree lambda separation ^ 4 - 3 * testAlpha degree lambda) →
      |((w : ℤ) * c + (Delta / Nat.gcd R Delta : ℕ) : ℝ)| ≤
        (Y ^ zeta) ^ (modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4) →
      |(w : ℝ) * cstar| ≤
        (Y ^ zeta) ^ (modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4) →
      ∀ (leading m referenceMultiplier D T target : ℝ) (n : ℤ),
      Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
      (rows first).eval (n : ℝ) = leading * m ^ degree →
      (rows second).eval (n : ℝ) = leading * referenceMultiplier ^ degree →
      D / T = (c : ℝ) + (Delta : ℝ) / R →
      D / target = (cstar : ℝ) + (Deltastar : ℝ) / R →
      RowNonresonance (fun v : active => (rows v).eval (n : ℝ))
        ((Y ^ zeta) ^ (weightF auxiliaryDegree B : ℝ)) (Y ^ (-tau)) →
      (Y ^ zeta) ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar auxiliaryDegree R
        (twoRowCoefficients second second ((degree : ℤ) * z * w * l * Deltastar) 0) n) →
      LinearRowAvoidance (fun v : active => (rows v).eval (n : ℝ))
        (fun v : active => linearConstraintMultiplier auxiliaryDegree representation.denominator (order v))
        ((Y ^ zeta) ^ (40 * (weightG auxiliaryDegree B : ℝ)))
        ((z : ℝ) * multibaseSlopeLeading degree leading m referenceMultiplier
          (constraintDenominator auxiliaryDegree representation.denominator) D T target k l)
        (Y ^ (-(3 * tau / 2))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_multibase_actual_scalar_avoidance (κ := κ) degree auxiliaryDegree baseCount B
      hdegree hauxiliary hB hcard hlambda hlambda1 hsep homega hC htau hzeta hsmall,
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_multibase_large_numerators hdegree baseCount hlambda hlambda1 hsep)]
    with Y hY havoid hnumerators
  intro rows order active representation control first second z k l c cstar R Delta Deltastar w hR hRheight
    hz hk hl hlarge hc hcstar leading m referenceMultiplier D T target n hnLow hnHigh
    hfirst hsecond hresidue htarget tests hscalar
  have hnum := hnumerators κ first second z k l c cstar R Delta Deltastar hz hk hl hlarge hc hcstar
  have hrelation := representation.multibase_large_scalar_auxiliary degree auxiliaryDegree first second
    z k l c cstar hR Delta Deltastar leading m referenceMultiplier D T target n
    hfirst hsecond hresidue htarget
  have hwR : (w : ℝ) ≤ R := by exact_mod_cast Nat.div_le_self R (Nat.gcd R Delta)
  have hw : (w : ℝ) ≤ Y ^ zeta := hwR.trans hRheight
  exact havoid rows order active representation control R w hR hRheight hw
    _ _ hnum.1 hnum.2 n hnLow hnHigh tests hscalar _ hrelation

end
end GelfondSarnak.Transfer.PolynomialRows
