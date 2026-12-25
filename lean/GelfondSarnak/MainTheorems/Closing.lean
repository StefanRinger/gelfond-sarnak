import GelfondSarnak.AutomaticOrbits.MainUnconditional
import GelfondSarnak.PisotOrbits.MorphicIntegral
import GelfondSarnak.PisotOrbits.MasterC
import GelfondSarnak.PisotNumeration.CNegUFinal
import GelfondSarnak.PisotNumeration.CNegHMain
import GelfondSarnak.PisotNumeration.CXFnwSepOppTwo
import GelfondSarnak.PisotNumeration.CXFcmHolds
import GelfondSarnak.Barge.Main
import GelfondSarnak.MainTheorems.SmallCoefficients
import GelfondSarnak.LocalLaws.BlockBoxOf
import GelfondSarnak.LocalLaws.BlockResultA
import GelfondSarnak.LocalLaws.BlockRetLMain
import GelfondSarnak.LocalLaws.BlockSampMain

/-!
# Statements obtained by inserting proved hypotheses

Each theorem here applies an implication `…_of` to theorems `…_holds`, so that every statement
of the library that the paper needs has a theorem of exactly its type.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotOrbits

/-- Paper: `master:C` (i), all rows of Table `tab:numeration-scores`, without premise. -/
theorem masterCPartOne_holds : MasterCPartOneStatement :=
  masterCStatement_holds.1

end GelfondSarnak.PisotOrbits

namespace GelfondSarnak.PisotNumeration

/-- Paper: `c:pisot-character`, case (B), without premise. -/
theorem cCharCaseB_holds : CCharCaseBStatement :=
  caseB_holds Barge.weakFiniteness_holds MainTheorems.cSmallCoefficientsStatement_holds

/-- Paper: `c:small-coefficients`, the summed form used in Appendix C. -/
theorem cSmallCoefficientsSum_holds : CSmallCoefficientsSum :=
  MainTheorems.cSmallCoefficientsStatement_holds.1

/-- Paper: `c:pisot-separation`, case (B), part 2, without premise. -/
theorem cNegSepTwoStatement_holds : CNegSepTwoStatement :=
  cnegSepTwo_holds cSmallCoefficientsSum_holds

/-- Paper: `c:negative-window`, opposite-side mixed rows, without premise. -/
theorem cxfnwSepOppStatement_holds : CXFnwSepOppStatement :=
  cxfnw_sepOpp_holds cSmallCoefficientsSum_holds

/-- Paper: `c:full-automata`, eq. (c:full-centred) (centred comparison), without
hypotheses: `cxfcm_comparison_holds` with weak finiteness and the small-coefficient bound. -/
theorem cxfcm_holds : CXFcmStatement :=
  cxfcm_comparison_holds Barge.weakFiniteness_holds MainTheorems.cSmallCoefficientsStatement_holds

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.LocalLaws

/-- Paper: Section `cllt:block-transfer`, the uniform box bounds for the block score. -/
theorem blockBox_holds : BlockBoxStatement :=
  blockBox_of costRetLocal_holds blockSampling_holds

/-- Paper: Section `cllt:block-transfer`, the first estimate of `cllt:blockresult` (i). -/
theorem blockTransfer_holds : BlockTransferStatement :=
  blockTransfer_of_box blockBox_holds

end GelfondSarnak.LocalLaws
