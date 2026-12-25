import GelfondSarnak.GRH.PolynomialDyadicSum
import GelfondSarnak.GRH.PolynomialSignedBase

/-!
# The signed polynomial degree induction with its exact remaining input

The only open estimate is the explicitly local minor-arc bound from the
paper. The base case, rational-major-arc step, variation cost, logarithm
absorption, dyadic summation and progression insertion are all proved.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:polynomial-twist. A single genuine local minor-arc estimate suffices for its
own degree step. -/
theorem polynomialTwistEstimate_succ_of_minorArcEstimate (degree : ℕ)
    (minorArc : ProofInputs.PolynomialMinorArcEstimate (degree + 1))
    (lowerDegree : PolynomialTwistEstimate degree) :
    PolynomialTwistEstimate (degree + 1) := by
  apply polynomialTwistEstimate_of_unprogressed (by omega)
  exact unprogressedPolynomialTwistEstimate_of_dyadic (degree + 1)
    (dyadicPolynomialTwistEstimate_succ_of_minorArcEstimate degree minorArc lowerDegree)

/-- Paper: a:polynomial-twist. The complete successor step uses only
the preceding progression estimate and the exact local minor-arc input.
Fourier insertion happens after the unprogressed next-degree estimate. -/
theorem polynomialTwistEstimate_succ_of_localMinor
    (minorArc : ProofInputs.PolynomialMinorArcInput) (degree : ℕ)
    (lowerDegree : PolynomialTwistEstimate degree) :
    PolynomialTwistEstimate (degree + 1) :=
  polynomialTwistEstimate_succ_of_minorArcEstimate degree
    (minorArc (degree + 1) (by omega)) lowerDegree

/-- Paper: a:polynomial-twist. The full fixed-degree statement follows from Dirichlet GRH
and the local minor-arc estimate, a hypothesis here (proved in
`GRH/PolynomialHigherMinorArcs.lean`). -/
theorem grh_polynomialTwistEstimate
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (minorArc : ProofInputs.PolynomialMinorArcInput) (degree : ℕ) :
    PolynomialTwistEstimate degree := by
  induction degree with
  | zero => exact grh_polynomialTwistEstimate_zero hGRH
  | succ degree ih => exact polynomialTwistEstimate_succ_of_localMinor minorArc degree ih

end
end GelfondSarnak.GRH
