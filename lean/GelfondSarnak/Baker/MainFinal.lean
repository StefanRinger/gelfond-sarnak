import GelfondSarnak.Baker.MainKernel
import GelfondSarnak.Baker.MainAssembly
import GelfondSarnak.Baker.ParamArithmetic
import GelfondSarnak.Baker.SiegelBound
import GelfondSarnak.Baker.ArithPair
import GelfondSarnak.Baker.ArithGolden
import GelfondSarnak.Baker.ReductionKummer
import GelfondSarnak.Baker.ParityJets
import GelfondSarnak.Baker.AnalyticStep
import GelfondSarnak.Baker.GapStep

/-!
# The Baker-type bound of the paper, Lemma `cllt:sparse` (final assembly)

Paper: `cllt:sparse`, eq. `cllt:jointbaker`. All statements of `Baker/Plan.lean` are
proved:
* the combination and the arithmetic: `tripleAuxiliaryFunction_holds` (Siegel),
  `tripleParameterArithmetic_holds`, `tripleKernel`, `kummerReduction`,
  `pairLowerBound`, `goldenPair`, `goldenHeight`, `bakerGoldenAssembly`;
* the analytic and algebraic steps: `tripleValueGap_holds`, `tripleAnalyticHalfLatticeStep_holds`,
  `tripleKummerParitySeparation_holds`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Baker

/-- CW Proposition 1 for `b₁ log u + b₂ log v + N log w` (three logarithms, Kummer case). -/
theorem bakerTriple_holds : BakerTripleStatement :=
  tripleKernel tripleAuxiliaryFunction_holds tripleValueGap_holds
    tripleAnalyticHalfLatticeStep_holds tripleKummerParitySeparation_holds
    tripleParameterArithmetic_holds

/-- **Paper, Lemma `cllt:sparse`, eq. `cllt:jointbaker`** (weak Baker-type bound for
`h log φ + j log q + log((x + yφ)/z)`), without hypotheses. -/
theorem bakerGoldenWeak_holds : BakerGoldenWeakStatement :=
  bakerGoldenAssembly bakerTriple_holds kummerReduction pairLowerBound goldenPair goldenHeight

end GelfondSarnak.Baker
