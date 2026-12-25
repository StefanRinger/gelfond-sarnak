import GelfondSarnak.LocalLaws.RankMomStage1
import GelfondSarnak.LocalLaws.RankGridReadout

/-!
# The moment comparison (cllt:pmom) without hypotheses

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner` and the first display block of
Section "The common local inversion", (cllt:pmom): `pllt_moment_input_of` (`RankMomStage1`)
applied to the smoothed digit readouts `plltDigitReadout_holds` (`RankGridReadout`).
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-- Paper: (cllt:pmom), the moment comparison of Section `cllt:pisot-inner`. -/
theorem plltMomentInput_holds : PlltMomentInputStatement :=
  pllt_moment_input_of plltDigitReadout_holds

end GelfondSarnak.LocalLaws
