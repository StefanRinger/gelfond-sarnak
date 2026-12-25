import GelfondSarnak.LocalLaws.RankPlltCor
import GelfondSarnak.LocalLaws.RankMomStage2

/-!
# Theorem `cllt:pllt` and Corollary `cllt:multinacci`, unconditional

Paper, `appendices/pisot-laws.tex`: Theorem `cllt:pllt` (with its replacement sentence) and
Corollary `cllt:multinacci`. The moment comparison (cllt:pmom) is `plltMomentInput_holds`
(`RankMomStage2`, from `plltDigitReadout_holds` and `plltInnerPhase_holds`); it is inserted
into the theorems of `RankPlltMain` and `RankPlltCor`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-- Paper: Theorem `cllt:pllt` (= `cllt:gllt`, "Pisot and rank local laws"). -/
theorem pllt_holds : PlltStatement := plltStatement_of plltMomentInput_holds

/-- Paper: Theorem `cllt:pllt`, the replacement sentence for the residue probability. -/
theorem plltResonanceReplacement_holds : PlltResonanceReplacementStatement :=
  plltResonanceReplacement_of plltMomentInput_holds

/-- Paper: Corollary `cllt:multinacci` ("Multinacci ranks, including Tribonacci"). -/
theorem clltMultinacci_holds : CLLTMultinacciStatement :=
  clltMultinacci_of plltMomentInput_holds

end GelfondSarnak.LocalLaws
