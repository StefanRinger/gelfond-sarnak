import GelfondSarnak.AutomaticOrbits.DilationFinal
import GelfondSarnak.AutomaticOrbits.DilationF1Final

/-!
# Proposition `b:fixed-dilation-correlation`

Paper, Proposition `b:fixed-dilation-correlation` (`appendices/integer-fixed.tex`), with every
input proved:

* `b:two-slopes` in both cases (`ArithmeticTools.twoSlopesAutomatonStatement_holds`,
  `ArithmeticTools.twoSlopesScalarStatement_holds`),
* the changed local theorem for two readouts (`dilTwoReadoutLocal_holds`),
* the arithmetic preparations `F1` (`dilSepModel_holds`), `F2`
  (`dilPurePowerModel_holds`) and `F3` (`dilAffineModel_holds`).
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: Proposition `b:fixed-dilation-correlation`. -/
theorem fixedDilationCorrelation_holds : FixedDilationCorrelationStatement :=
  fixedDilationCorrelation_of_sepModel dilSepModel_holds

end GelfondSarnak.AutomaticOrbits
