import GelfondSarnak.LocalLaws.MixedLargeQSFinal
import GelfondSarnak.LocalLaws.MixedLargeQLocG
import GelfondSarnak.LocalLaws.MixedLargeWords
import GelfondSarnak.LocalLaws.MixedLLTFinal

/-!
# Mixed laws: unconditional final theorems

Paper, Section `cllt:jointwords` (mixed Zeckendorf/base-`q` laws). The hypotheses of the
reductions are proved in:
* case Z: `mixedSamplingZ_holds`, `mixedLocalZ_holds`;
* case Q: `mixedSamplingQ_holds`, `mixedLocalQ_holds`;
* moments: `mixedMoments_holds`, `mixedModel_holds`, `centralComparisonDirectional_holds`.

This file composes them.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-- Paper: the box bounds of the proof of Theorem `cllt:jointlarge`, without hypotheses. -/
theorem mixedBoxBounds_holds : MixedBoxBoundsStatement :=
  mixedBoxBounds_of mixedSamplingZ_holds mixedLocalZ_holds mixedSamplingQ_holds mixedLocalQ_holds

/-- Paper: Theorem `cllt:jointlarge`, last sentence (one polynomial of degree one), without
hypotheses. -/
theorem mixedJointLargeSingle_holds : MixedJointLargeSingleStatement :=
  mixedJointLargeSingle_of mixedSamplingZ_holds mixedLocalZ_holds mixedSamplingQ_holds
    mixedLocalQ_holds

/-- Paper: the mixed character bound of Section `cllt:jointwords`, without hypotheses. -/
theorem mixedCharacter_holds : MixedCharacterStatement :=
  mixedCharacter_of mixedSamplingZ_holds mixedLocalZ_holds mixedSamplingQ_holds mixedLocalQ_holds

/-- Paper: the moment comparison of Section `cllt:mixed-inversion`, without hypotheses. -/
theorem mixedCentralComparison_holds : MixedCentralComparisonStatement :=
  mixedCentralComparison_of_moments centralComparisonDirectional_holds mixedMoments_holds
    mixedModel_holds

/-- Paper: the off-centre bound of Theorem `cllt:jointLLT`, without hypotheses. -/
theorem mixedOffCentre_holds : MixedOffCentreStatement :=
  mixedOffCentre_of_single mixedJointLargeSingle_holds

/-- Paper: Theorem `cllt:jointLLT` (joint local limit theorem), without hypotheses. -/
theorem mixedJointLLT_holds : MixedJointLLTStatement :=
  mixedJointLLT_of_single mixedJointLargeSingle_holds

/-- Paper: Corollary `cllt:jointwords`, without hypotheses. -/
theorem mixedJointWords_holds : MixedJointWordsStatement :=
  mixedJointWords_of mixedJointLarge_holds mixedJointLargeSingle_holds

end GelfondSarnak.LocalLaws
