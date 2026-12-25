import GelfondSarnak.AutomaticOrbits.DilationMain
import GelfondSarnak.AutomaticOrbits.TwoReadoutLocal
import GelfondSarnak.ArithmeticTools.TwoSlopesScalar
import GelfondSarnak.AutomaticOrbits.DilationPurePowerModel

/-!
# Final assembly of `FixedDilationCorrelationStatement`

Paper, Proposition `b:fixed-dilation-correlation`, with every proved input inserted:

* `b:two-slopes` for automaton entries (`ArithmeticTools.twoSlopesAutomatonStatement_holds`),
* `b:two-slopes` for a single active scalar digit character
  (`ArithmeticTools.twoSlopesScalarStatement_holds`),
* the changed local theorem for two readouts (`dilTwoReadoutLocal_holds`),
* the affine case `s = 1` of the preparation of `F2`/`F3` (`dilAffineModel_holds`),
* the pure-power case `s ≥ 2` of the preparation of `F2` (`dilPurePowerModel_holds`).
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: Proposition `b:fixed-dilation-correlation`. Remaining hypotheses: the `b:two-slopes` for
a single active scalar digit character (`hS`) and the arithmetic preparations `DilSepModelStatement`
(`F1`, two or more positive-degree terms) and `DilPurePowerModelStatement` (`F2`, a pure power plus
a constant, `s ≥ 2`). -/
theorem fixedDilationCorrelation_of_open (hS : ArithmeticTools.TwoSlopesScalarStatement.{0, 0})
    (hSep : DilSepModelStatement) (hPure : DilPurePowerModelStatement) :
    FixedDilationCorrelationStatement :=
  fixedDilationCorrelation_of_rest hS dilTwoReadoutLocal_holds hSep hPure

/-- Paper: Proposition `b:fixed-dilation-correlation`, with both cases of the `b:two-slopes`
inserted. Remaining hypotheses: the arithmetic preparations `DilSepModelStatement` (`F1`, two or
more positive-degree terms) and `DilPurePowerModelStatement` (`F2`, a pure power plus a constant,
`s ≥ 2`). -/
theorem fixedDilationCorrelation_of_preparations (hSep : DilSepModelStatement)
    (hPure : DilPurePowerModelStatement) : FixedDilationCorrelationStatement :=
  fixedDilationCorrelation_of_open ArithmeticTools.twoSlopesScalarStatement_holds.{0, 0} hSep hPure

/-- Paper: Proposition `b:fixed-dilation-correlation`, with both cases of the `b:two-slopes`, the
local theorem and the preparation `F2` (`dilPurePowerModel_holds`) inserted. Remaining hypothesis:
the arithmetic preparation `DilSepModelStatement` (`F1`, two or more positive-degree terms). -/
theorem fixedDilationCorrelation_of_sepModel (hSep : DilSepModelStatement) :
    FixedDilationCorrelationStatement :=
  fixedDilationCorrelation_of_preparations hSep dilPurePowerModel_holds

end GelfondSarnak.AutomaticOrbits
