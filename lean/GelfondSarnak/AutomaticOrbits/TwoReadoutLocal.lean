import GelfondSarnak.AutomaticOrbits.TwoReadoutClosing
import GelfondSarnak.AutomaticOrbits.TwoReadoutAffineClosing

/-!
# The local theorem for two readouts

Paper, `integer-fixed.tex` ("A pure power plus a constant", "Changes to local elimination
for two readouts"): Theorem `b:local-window` for the two readouts `cU`, `dU` of one model `U`, with
the retained test `DilTwoRetainedTest` (Lemma `b:two-slopes`) as a premise of the conclusion.

The statement `DilTwoReadoutLocalStatement` (`DilationTwoStatements.lean`) follows from the
nonlinear branch (`twoReadoutNonlinear_holds`, degree at least two, with the root-test cap) and
the affine branch (`twoReadoutAffine_holds`, degree one, every smaller epsilon), assembled by
`dilTwoReadoutLocal_of_branches`.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper, `integer-fixed.tex`: the two-readout local theorem. -/
theorem dilTwoReadoutLocal_holds : DilTwoReadoutLocalStatement :=
  dilTwoReadoutLocal_of_branches twoReadoutNonlinear_holds twoReadoutAffine_holds

end GelfondSarnak.AutomaticOrbits
