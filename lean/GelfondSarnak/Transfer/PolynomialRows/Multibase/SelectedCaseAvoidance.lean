module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ActualTestBudgets
public import GelfondSarnak.Transfer.PolynomialRows.Slopes.SelectedLeading

@[expose] public section

/-! The three actual scalar alternatives are selected test by test and
give every selected leading-phase avoidance test on the original good set. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- The actual original integer numerator vector for one selected lower
test. The choice depends only on the explicit cancellation and residue
alternatives and does not change any original row label. -/
def selectedScalarCoefficients {κ Label : Type*} {H Q : ℕ}
    (degree : ℕ) (multiplier : Label → ℝ) (position : Label → ℤ)
    (modulus : Label → ℕ → ℝ) (reference : Label) (target N rho : ℝ)
    (rowLabel : Label → κ) (differenceRow : κ) (R Deltastar : ℕ)
    (Delta : Label → ℕ → ℕ) (i : LowerTestIndex Label H Q) (z : ℤ) : κ → ℤ :=
  if lowerSlopeCancellation multiplier modulus reference target i then
    twoRowCoefficients differenceRow differenceRow
      (-(degree : ℤ) * ((degree - 1 : ℕ) : ℤ) * z * i.targetFrequency *
        (position i.label - position reference) * Deltastar) 0
  else if (Delta i.label i.height : ℝ) ≤ N ^ (rho / 2) then
    twoRowCoefficients (rowLabel i.label) (rowLabel reference)
      ((degree : ℤ) * z * i.frequency * Delta i.label i.height)
      ((degree : ℤ) * z * i.targetFrequency * Deltastar)
  else
    twoRowCoefficients (rowLabel reference) (rowLabel reference)
      ((degree : ℤ) * z * (R / Nat.gcd R (Delta i.label i.height) : ℕ) *
        i.targetFrequency * Deltastar) 0

/-- Paper: b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar.
On the literal scalar-good set all selected original leading phases have
the required weight avoidance. Each actual lower test chooses its own
genuine residue branch. The hypotheses are only the original row control,
the elementary actual residue geometry, and the explicit scalar distances. -/
theorem eventually_all_selected_phase_avoidance {κ Label : Type*} [Fintype κ] [Fintype Label]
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
      ∀ (H Q M R Deltastar : ℕ), 1 ≤ Q → 1 ≤ R → (R : ℝ) ≤ Y ^ zeta →
      (Q : ℝ) ≤ (Y ^ zeta) ^ (testOmega degree lambda separation ^ 4) →
      (M : ℝ) ≤ (Y ^ zeta) ^ modulusConstant baseCount degree →
      ∀ (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
        (multiplier : Label → ℝ) (position : Label → ℤ)
        (modulus : Label → ℕ → ℝ) (reference : Label) (target leading D : ℝ)
        (rowLabel : Label → κ) (differenceRow : κ)
        (Delta : Label → ℕ → ℕ) (c : Label → ℕ → ℤ) (cstar n : ℤ),
      Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
      (∀ a, (rows (rowLabel a)).eval (n : ℝ) = leading * multiplier a ^ degree) →
      (rows differenceRow).eval (n : ℝ) = leading * multiplier reference ^ (degree - 1) →
      D / target = (cstar : ℝ) + (Deltastar : ℝ) / R →
      |(cstar : ℝ)| ≤ M →
      |(Deltastar : ℝ) / R| ≤ (Y ^ zeta) ^ (-(3 * testAlpha degree lambda)) →
      (∀ i : lowerTestFamily H Q lowerHeight near,
        D / modulus i.val.label i.val.height = (c i.val.label i.val.height : ℝ) +
          (Delta i.val.label i.val.height : ℝ) / R ∧
        Delta i.val.label i.val.height ≤ M ∧ |(c i.val.label i.val.height : ℝ)| ≤ M ∧
        |((position i.val.label - position reference : ℤ) : ℝ)| ≤
          (Y ^ zeta) ^ (testOmega degree lambda separation ^ 4) ∧
        ((Delta i.val.label i.val.height : ℝ) ≤ (Y ^ zeta) ^ (testRho degree lambda / 2) →
          |(Delta i.val.label i.val.height : ℝ) / R| ≤ (Y ^ zeta) ^ (-(3 * testAlpha degree lambda))) ∧
        (¬ (Delta i.val.label i.val.height : ℝ) ≤ (Y ^ zeta) ^ (testRho degree lambda / 2) →
          |((R / Nat.gcd R (Delta i.val.label i.val.height) : ℕ) : ℝ) * Deltastar / R| ≤
            Q * (Y ^ zeta) ^ (-(3 * testAlpha degree lambda)))) →
      RowNonresonance (fun v : active => (rows v).eval (n : ℝ))
        ((Y ^ zeta) ^ (weightF auxiliaryDegree B : ℝ)) (Y ^ (-tau)) →
      (∀ i : lowerTestFamily H Q lowerHeight near, ∀ z : ℤ, z ≠ 0 →
        |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * testOmega degree lambda separation) →
        (Y ^ zeta) ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar auxiliaryDegree R
          (selectedScalarCoefficients degree multiplier position modulus reference target (Y ^ zeta)
            (testRho degree lambda) rowLabel differenceRow R Deltastar Delta i.val z) n)) →
      ∀ i : lowerTestFamily H Q lowerHeight near, ∀ z : ℤ, z ≠ 0 →
        |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * testOmega degree lambda separation) →
        LinearRowAvoidance (fun v : active => (rows v).eval (n : ℝ))
          (fun v : active => linearConstraintMultiplier auxiliaryDegree representation.denominator (order v))
          ((Y ^ zeta) ^ (40 * (weightG auxiliaryDegree B : ℝ)))
          ((z : ℝ) * selectedSlopeBeta degree leading multiplier (fun a => (position a : ℝ))
            (constraintDenominator auxiliaryDegree representation.denominator) D modulus reference target i.val)
          (Y ^ (-(3 * tau / 2))) := by
  filter_upwards [(tendsto_rpow_atTop hzeta).eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_multibase_small_phase_avoidance (κ := κ) degree auxiliaryDegree baseCount B
      hdegree hauxiliary hB hcard hlambda hlambda1 hsep homega hC htau hzeta hsmall,
    eventually_multibase_large_phase_avoidance (κ := κ) degree auxiliaryDegree baseCount B
      hdegree hauxiliary hB hcard hlambda hlambda1 hsep homega hC htau hzeta hsmall,
    eventually_multibase_difference_phase_avoidance (κ := κ) degree auxiliaryDegree baseCount B
      hdegree hauxiliary hB hcard hlambda hlambda1 hsep homega hC htau hzeta hsmall]
    with Y hN hsmallCase hlargeCase hdifferenceCase
  intro rows order active representation control H Q M R Deltastar hQ hR hRheight hQheight hM
    lowerHeight near multiplier position modulus reference target leading D rowLabel differenceRow Delta c cstar n
    hnLow hnHigh hrows hdifference htarget hcstar hstar hgeometry tests hscalars i z hz0 hz
  have hg := hgeometry i
  have hf := lowerTestFamily_real_frequency_budget (by linarith : 1 ≤ Y ^ zeta)
    hQ hQheight lowerHeight near i
  have hint := multibase_integral_factors hN M R (Delta i.val.label i.val.height)
    (c i.val.label i.val.height) cstar (position i.val.label - position reference)
    hM hRheight hg.2.1 hg.2.2.1 hcstar hg.2.2.2.1
  have hscalar := hscalars i z hz0 hz
  by_cases hc : lowerSlopeCancellation multiplier modulus reference target i.val
  · have hdiff : |((position i.val.label - position reference : ℤ) : ℝ) * Deltastar / R| ≤
        (Y ^ zeta) ^ (testOmega degree lambda separation ^ 4 - 3 * testAlpha degree lambda) := by
      have hh := multibase_residue_factors (by linarith : 1 ≤ Y ^ zeta) Q R Deltastar 0
        (position i.val.label - position reference) hQheight hstar (by simp; positivity) hg.2.2.2.1
      exact hh.2
    simp only [selectedScalarCoefficients, if_pos hc] at hscalar
    simp only [selectedSlopeBeta, if_pos hc]
    exact hdifferenceCase rows order active representation control differenceRow z i.val.targetFrequency
      (position i.val.label) (position reference) cstar R Deltastar hR hRheight hz hf.2 hdiff hint.2.2.2.2
      leading (multiplier reference) D target n hnLow hnHigh hdifference htarget tests hscalar
  · simp only [selectedScalarCoefficients, if_neg hc] at hscalar
    simp only [selectedSlopeBeta, if_neg hc]
    by_cases hsmallDelta : (Delta i.val.label i.val.height : ℝ) ≤ (Y ^ zeta) ^ (testRho degree lambda / 2)
    · simp only [if_pos hsmallDelta] at hscalar
      exact hsmallCase rows order active representation control (rowLabel i.val.label) (rowLabel reference)
        z i.val.frequency i.val.targetFrequency (c i.val.label i.val.height) cstar R
        (Delta i.val.label i.val.height) Deltastar hR hRheight hz hf.1 hf.2
        (hg.2.2.2.2.1 hsmallDelta) hstar hint.1 hint.2.1 leading (multiplier i.val.label)
        (multiplier reference) D (modulus i.val.label i.val.height) target n hnLow hnHigh
        (hrows _) (hrows _) hg.1 htarget tests hscalar
    · simp only [if_neg hsmallDelta] at hscalar
      have hl := (multibase_residue_factors (by linarith : 1 ≤ Y ^ zeta) Q R Deltastar
        (R / Nat.gcd R (Delta i.val.label i.val.height)) (position i.val.label - position reference)
        hQheight hstar (hg.2.2.2.2.2 hsmallDelta) hg.2.2.2.1).1
      exact hlargeCase rows order active representation control (rowLabel i.val.label) (rowLabel reference)
        z i.val.frequency i.val.targetFrequency (c i.val.label i.val.height) cstar R
        (Delta i.val.label i.val.height) Deltastar hR hRheight hz hf.1 hf.2 hl hint.2.2.1 hint.2.2.2.1
        leading (multiplier i.val.label) (multiplier reference) D (modulus i.val.label i.val.height) target n
        hnLow hnHigh (hrows _) (hrows _) hg.1 htarget tests hscalar

end
end GelfondSarnak.Transfer.PolynomialRows
