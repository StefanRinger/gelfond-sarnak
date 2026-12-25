import GelfondSarnak.GRH.PolynomialInduction
import GelfondSarnak.GRH.LinearMinorArcs

/-!
# The complete linear polynomial twist and the remaining higher-degree input

Degree zero is supplied by the actual Dirichlet-GRH progression theorem.
Degree one uses the proved geometric Type I bound, rational-packing Type II
bound and exact arithmetic transfer. The all-degree result consequently needs only the explicitly
higher-degree local minor-arc estimates.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:linear-minor. The first local minor-arc component is a
proved theorem, independent of GRH and of every higher-degree input. -/
theorem polynomialMinorArcEstimate_one : ProofInputs.PolynomialMinorArcEstimate 1 :=
  polynomialMinorArcInput_one

/-- Paper: a:polynomial-twist. Every real polynomial of degree at most
one has the stated uniform progression power saving under Dirichlet GRH.
The minor-arc case is proved. -/
theorem grh_linearPolynomialTwistEstimate
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) :
    PolynomialTwistEstimate 1 :=
  polynomialTwistEstimate_succ_of_minorArcEstimate 0 polynomialMinorArcEstimate_one
    (grh_polynomialTwistEstimate_zero hGRH)

/-- Paper: a:polynomial-twist. The local minor-arc estimates in degrees at least two imply
the estimates in all degrees, since the degree-one estimate is proved above. -/
theorem polynomialMinorArcInput_of_higher
    (higher : ProofInputs.HigherPolynomialMinorArcInput) :
    ProofInputs.PolynomialMinorArcInput := by
  intro degree hdegree
  by_cases hone : degree = 1
  · subst degree
    exact polynomialMinorArcEstimate_one
  · exact higher degree (by omega)

/-- Paper: a:polynomial-twist. The full fixed-degree induction requires
Dirichlet GRH and the minor-arc estimates in degrees at least two
(`higherPolynomialMinorArcInput` in `GRH/PolynomialHigherMinorArcs.lean`). -/
theorem grh_polynomialTwistEstimate_of_higherMinor
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (higher : ProofInputs.HigherPolynomialMinorArcInput) (degree : ℕ) :
    PolynomialTwistEstimate degree :=
  grh_polynomialTwistEstimate hGRH (polynomialMinorArcInput_of_higher higher) degree

end
end GelfondSarnak.GRH
