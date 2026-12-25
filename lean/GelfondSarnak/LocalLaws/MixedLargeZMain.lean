import GelfondSarnak.LocalLaws.MixedLargeSTypeIm
import GelfondSarnak.LocalLaws.MixedLargeSIIMain
import GelfondSarnak.LocalLaws.MixedLargeLocalZ
import GelfondSarnak.LocalLaws.MixedLargeChain

/-!
# Case Z: the sampling statement and Theorem `cllt:jointlarge`

Paper, Appendix `pisot-laws.tex`, Theorem `cllt:jointlarge`, eq. `cllt:jointbound`
(`s ≥ 2`, or `s = 1` with `|S_z| = 1`): the sampling statement of case Z
(`mixedSamplingZ_holds`, Type I from `MixedLargeSTypeIm`, Type II from `MixedLargeSIIMain`)
together with the local statement of case Z (`mixedLocalZ_holds`) gives
`MixedJointLargeStatement` through the chain of `MixedLargeChain`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-- Paper: Sections `cllt:mixed-translation`, `cllt:mixed-tests`, case Z: the sampling
statement (Type I and Type II boxes). -/
theorem mixedSamplingZ_holds : MixedSamplingStatementZ :=
  mixedSamplingZ_of mixedSamplingTypeIZ_holds mixedSamplingTypeIIZ_holds

/-- Paper: Theorem `cllt:jointlarge` (Mixed character bounds), eq. `cllt:jointbound`. -/
theorem mixedJointLarge_holds : MixedJointLargeStatement :=
  mixedJointLarge_of mixedSamplingZ_holds mixedLocalZ_holds

end GelfondSarnak.LocalLaws
