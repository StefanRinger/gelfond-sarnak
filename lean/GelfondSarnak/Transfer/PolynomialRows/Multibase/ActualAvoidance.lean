module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.DecayAvoidance
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ScalarParameters

@[expose] public section

/-! The exact multibase rational decay and integer heights fit the genuine
weight-avoidance argument after choosing an auxiliary clearing degree. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- The auxiliary denominator reserve is strictly smaller than the
paper's actual multibase rational decay `5 alpha / 2`. -/
theorem multibase_auxiliary_decay_margin {degree auxiliaryDegree : ℕ}
    (hdegree : 2 ≤ degree) (hauxiliary : 1 ≤ auxiliaryDegree)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation)
    (homega : rowOmega auxiliaryDegree ≤ testOmega degree lambda separation) :
    rowOmega auxiliaryDegree ^ 3 < 5 * testAlpha degree lambda / 2 := by
  have hcube := rowOmega_cube_le hauxiliary
  have ho := testOmega_bounds hdegree hlambda hlambda1 hsep
  have hnu := (testNu_bounds hdegree hlambda hsep).2.1
  have ha := (testAlpha_bounds hdegree hlambda hlambda1).1
  linarith

/-- Paper: b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar.
The actual rational mass `2 N^(-5 alpha/2)` and integer coefficient height
`N^(2 C1)` imply the full original weight-avoidance tests. The auxiliary
weight degree controls only reconstruction; the actual multibase degree
and geometry retain their original quantitative parameters. -/
theorem eventually_multibase_actual_scalar_avoidance {κ : Type*} [Fintype κ]
    (degree auxiliaryDegree baseCount B : ℕ)
    (hdegree : 2 ≤ degree) (hauxiliary : 1 ≤ auxiliaryDegree)
    (hB : auxiliaryDegree + 10 ≤ B) (hcard : Fintype.card κ ≤ B)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation)
    (homega : rowOmega auxiliaryDegree ≤ testOmega degree lambda separation)
    (hC : modulusConstant baseCount degree ≤ (weightC auxiliaryDegree : ℝ))
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF auxiliaryDegree B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (representation : RowRepresentation rows order active),
        RepresentationControl representation auxiliaryDegree Y ((Y ^ zeta) ^ (rowOmega auxiliaryDegree ^ 4))
          (Y ^ (-40 * auxiliaryDegree * tau)) →
      ∀ (R w : ℕ), 1 ≤ R → (R : ℝ) ≤ Y ^ zeta → (w : ℝ) ≤ Y ^ zeta →
      ∀ q h : κ → ℤ,
        (∑ a, |(q a : ℝ) / R|) ≤ 2 * (Y ^ zeta) ^ (-(5 * testAlpha degree lambda / 2)) →
        (∀ a, |(h a : ℝ)| ≤ (Y ^ zeta) ^ (2 * modulusConstant baseCount degree)) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
        RowNonresonance (fun v : active => (rows v).eval (n : ℝ))
          ((Y ^ zeta) ^ (weightF auxiliaryDegree B : ℝ)) (Y ^ (-tau)) →
        (Y ^ zeta) ^ (-2 : ℝ) ≤
          circleNorm (representation.originalRationalScalar auxiliaryDegree R q n) →
      ∀ twist : ℝ,
        (w : ℝ) * twist - representation.originalRationalScalar auxiliaryDegree R q n =
          representation.originalRationalScalar auxiliaryDegree 1 h n →
        LinearRowAvoidance (fun v : active => (rows v).eval (n : ℝ))
          (fun v : active => linearConstraintMultiplier auxiliaryDegree representation.denominator (order v))
          ((Y ^ zeta) ^ (40 * (weightG auxiliaryDegree B : ℝ))) twist (Y ^ (-(3 * tau / 2))) := by
  have hdecay := multibase_auxiliary_decay_margin hdegree hauxiliary hlambda hlambda1 hsep homega
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_actual_scalar_avoidance_decay (κ := κ) auxiliaryDegree B hauxiliary hB hdecay hcard
      htau hzeta hsmall] with Y hY havoid
  intro rows order active representation control R w hR hRHeight hw q h hq hh n hnLow hnHigh
    tests hscalar twist hrelation
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  exact havoid rows order active representation control R w hR hRHeight hw q h hq
    (fun a => (hh a).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)))
    n hnLow hnHigh tests hscalar twist hrelation

end
end GelfondSarnak.Transfer.PolynomialRows
