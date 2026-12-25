import GelfondSarnak.LocalLaws.MixedComparison
import GelfondSarnak.LocalLaws.MixedModelMarkov
import GelfondSarnak.LocalLaws.ToolsLattice
import GelfondSarnak.LocalLaws.ToolsLatticeTorus
import GelfondSarnak.LocalLaws.ToolsCentralLarge

/-!
# Mixed laws: assembly of Theorem `cllt:jointLLT` from the remaining inputs

The proved tools of `latticeInversion_holds`, `latticeTorusOffCentre_holds`,
`centralComparisonDirectional_holds`, and Lemma `a:markov-moments` through `mixedModel_holds`
are inserted directly. The remaining inputs are Lemma `cllt:jointmom` (`MixedMomentsStatement`)
and the last sentence of Theorem `cllt:jointlarge` (`MixedJointLargeSingleStatement`).
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-- Paper: eq. `cllt:jointgauss` (strengthened form), from Lemma `cllt:jointmom`. -/
theorem mixedCentralGauss_of_moments (hMo : MixedMomentsStatement) :
    MixedCentralGaussStatement :=
  mixedCentralGauss_of_comparison
    (mixedCentralComparison_of_moments centralComparisonDirectional_holds hMo mixedModel_holds)
    mixedModel_holds

/-- Paper: Theorem `cllt:jointLLT`, from Lemma `cllt:jointmom` and the last sentence of
Theorem `cllt:jointlarge`. -/
theorem mixedJointLLT_of_moments (hMo : MixedMomentsStatement)
    (hS : MixedJointLargeSingleStatement) : MixedJointLLTStatement :=
  mixedJointLLT_of_gauss latticeInversion_holds latticeTorusOffCentre_holds
    (mixedCentralGauss_of_moments hMo) (mixedOffCentre_of_single hS)

end GelfondSarnak.LocalLaws
