import GelfondSarnak.Subspace.NegativeFrequency
import GelfondSarnak.Subspace.SubspaceHolds

/-!
# Consequences of the subspace theorem

* `smallCoefficients_holds`: Lemma `c:small-coefficients` of the paper, first assertion, for any
  number of summands, from the fixed-form subspace theorem `subspace_holds`.
* `negativeFrequency_holds`: its consequence `c:negative-frequency`.
-/

namespace GelfondSarnak.Subspace

/-- Lemma `c:small-coefficients` of the paper, first assertion. -/
theorem smallCoefficients_holds : SmallCoefficientsStatement :=
  smallCoefficients_of subspace_holds

/-- The consequence `c:negative-frequency` of Lemma `c:small-coefficients`. -/
theorem negativeFrequency_holds : NegativeFrequencyStatement :=
  negativeFrequency_of smallCoefficients_holds

end GelfondSarnak.Subspace
