import GelfondSarnak.AutomaticOrbits.DilationSepScalar
import GelfondSarnak.AutomaticOrbits.DilationRetained
import GelfondSarnak.AutomaticOrbits.DilationPowerModel
import GelfondSarnak.AutomaticOrbits.DilationAffineModel
import GelfondSarnak.ArithmeticTools.TwoSlopesAutomaton

/-!
# Assembly of `FixedDilationCorrelationStatement`

Paper, `appendices/integer-fixed.tex`, Proposition `b:fixed-dilation-correlation`: the three
cases of the proof ("Two or more positive-degree terms", "A pure power plus a constant",
"For `s = 1`"), each for the automaton product and for a single active scalar digit character,
assembled from the preparations of the cases and the changed local theorem for two readouts.
The case "two or more positive-degree terms" needs only the arithmetic preparation of the local
models of the inputs (`DilSepModelStatement`), for the product and for the scalar.

The retained two-readout tests of the cases "pure power" and `s = 1` come from the `b:two-slopes`
(`DilationRetained`); they enter through the proofs of the preparation statements.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: Proposition `b:fixed-dilation-correlation`, from the preparations of the three cases
and the changed local theorem for two readouts. -/
theorem fixedDilationCorrelation_of_leaves (hL : DilTwoReadoutLocalStatement)
    (hSep : DilSepModelStatement)
    (hPowP : DilPowerPreparationStatement) (hPowS : DilScalarPowerPreparationStatement) :
    FixedDilationCorrelationStatement :=
  fixedDilationCorrelation_of_cases
    (dilProductBlock_separated_of_translation (dilSepTranslation_of_model hSep))
    (dilProductBlock_power_of_translation (dilPowerTranslation_of_preparation hL hPowP)
      (fun _ h => Or.inl h))
    (dilProductBlock_power_of_translation (dilPowerTranslation_of_preparation hL hPowP)
      (fun _ h => Or.inr h))
    (dilScalarBlock_separated_of_translation (dilSepScalarTranslation_of_model hSep))
    (dilScalarBlock_power_of_translation (dilScalarPowerTranslation_of_preparation hL hPowS)
      (fun _ h => Or.inl h))
    (dilScalarBlock_power_of_translation (dilScalarPowerTranslation_of_preparation hL hPowS)
      (fun _ h => Or.inr h))

/-- Paper: Proposition `b:fixed-dilation-correlation`. Hypotheses: `b:two-slopes`
(automaton entries and scalar digit characters, `ArithmeticTools/Statements.lean`), the changed local
theorem for two readouts (`DilTwoReadoutLocalStatement`), and the two arithmetic
preparations of the local models of the inputs: `DilSepModelStatement` (two or more
positive-degree terms) and `DilPowerModelStatement` (a pure power plus a constant, and `s = 1`).
Both preparations concern only the polynomial inputs, not the automata. -/
theorem fixedDilationCorrelation_of (hA : ArithmeticTools.TwoSlopesAutomatonStatement.{0, 0})
    (hS : ArithmeticTools.TwoSlopesScalarStatement.{0, 0}) (hL : DilTwoReadoutLocalStatement)
    (hSep : DilSepModelStatement) (hPow : DilPowerModelStatement) :
    FixedDilationCorrelationStatement :=
  fixedDilationCorrelation_of_leaves hL hSep (dilPowerPreparation_of_model hA hPow)
    (dilScalarPowerPreparation_of_model hS hPow)

/-- Paper: Proposition `b:fixed-dilation-correlation`, with the affine case `s = 1` of the
preparation of `F2`/`F3` proved (`dilAffineModel_holds`). Remaining hypotheses: `hA`, `hS`, `hL`,
and the arithmetic preparations `DilSepModelStatement` (`F1`) and `DilPurePowerModelStatement`
(`F2`, `s ≥ 2`). -/
theorem fixedDilationCorrelation_of_pure (hA : ArithmeticTools.TwoSlopesAutomatonStatement.{0, 0})
    (hS : ArithmeticTools.TwoSlopesScalarStatement.{0, 0}) (hL : DilTwoReadoutLocalStatement)
    (hSep : DilSepModelStatement) (hPure : DilPurePowerModelStatement) :
    FixedDilationCorrelationStatement :=
  fixedDilationCorrelation_of hA hS hL hSep (dilPowerModel_of_cases hPure dilAffineModel_holds)

/-- Paper: Proposition `b:fixed-dilation-correlation`, with `b:two-slopes` for
automaton entries (`ArithmeticTools.twoSlopesAutomatonStatement_holds`) and the affine case `s = 1`
(`dilAffineModel_holds`) inserted. Remaining hypotheses: the scalar case (`hS`),
`hL`, and the arithmetic preparations `DilSepModelStatement` (`F1`) and
`DilPurePowerModelStatement` (`F2`, `s ≥ 2`). -/
theorem fixedDilationCorrelation_of_rest (hS : ArithmeticTools.TwoSlopesScalarStatement.{0, 0})
    (hL : DilTwoReadoutLocalStatement) (hSep : DilSepModelStatement)
    (hPure : DilPurePowerModelStatement) : FixedDilationCorrelationStatement :=
  fixedDilationCorrelation_of_pure ArithmeticTools.twoSlopesAutomatonStatement_holds.{0, 0} hS hL hSep
    hPure

end GelfondSarnak.AutomaticOrbits
