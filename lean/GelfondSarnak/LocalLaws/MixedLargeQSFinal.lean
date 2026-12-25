import GelfondSarnak.LocalLaws.MixedLargeQSTypeI
import GelfondSarnak.LocalLaws.MixedLargeQSIIMain

/-!
# Mixed character bounds, case Q: the sampling statement

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation`, `cllt:mixed-tests` and
the proof of `cllt:jointlarge`, case Q: the two halves with the fixed parameters of
`MixedLargeQSParams` give `MixedSamplingStatementQ`.

* Type I: `mixedSamplingTypeIQ_holds` (`MixedLargeQSTypeI`);
* Type II: `mixedSamplingTypeIIQ_holds` (`MixedLargeQSIIMain`);
* assembly: `mixedSamplingQ_of` (`MixedLargeQSParams`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, proof of `cllt:jointlarge`, case Q:
the sampling statement of case Q (`MixedLargeInterfaces`). -/
theorem mixedSamplingQ_holds : MixedSamplingStatementQ :=
  mixedSamplingQ_of mixedSamplingTypeIQ_holds mixedSamplingTypeIIQ_holds

end GelfondSarnak.LocalLaws
