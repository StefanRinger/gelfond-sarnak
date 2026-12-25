import GelfondSarnak.LocalLaws.BlockResultC
import GelfondSarnak.LocalLaws.BlockRetLMain
import GelfondSarnak.LocalLaws.BlockSampMain

/-!
# Theorem `cllt:blockresult`, without hypotheses

Paper, Appendix `pisot-laws.tex`, Theorem `cllt:blockresult` (block scores; Drmota–Müllner–
Spiegelhofer, Chapter 9, Problem 9): parts (i)–(iv) for all data satisfying (cllt:blockspan).
The transfer of Section `cllt:block-transfer` takes the local theorem with a retained factor
(`costRetLocal_holds`) and the sampling of the block score (`blockSampling_holds`); the cube
lemma `cllt:blockcube` enters through `blockCube_holds`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-- Paper: Theorem `cllt:blockresult`, without hypotheses. -/
theorem blockResult_holds : BlockResultStatement :=
  blockResult_of_local_sampling costRetLocal_holds blockSampling_holds

end GelfondSarnak.LocalLaws
