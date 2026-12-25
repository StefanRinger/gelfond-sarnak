import GelfondSarnak.AutomaticOrbits.NormalSufficient
import GelfondSarnak.AutomaticOrbits.NormalNecessary
import GelfondSarnak.AutomaticOrbits.NormalTests
import GelfondSarnak.AutomaticOrbits.NormalPositionsPower
import GelfondSarnak.Supplements.PowerCylinders
import GelfondSarnak.AutomaticOrbits.AperiodicAssembly
import GelfondSarnak.AutomaticOrbits.StrongMulAssembly
import GelfondSarnak.AutomaticOrbits.StrongMulShift

/-!
# The normality criterion `b:automatic-normality`

Paper: Theorem `b:automatic-normality` (`AutomaticNormalityStatement`, frozen in
`AutomaticOrbits/Statements.lean`).

Assembly (`automaticNormality_of_parts`, `AutomaticOrbits/NormalStatements.lean`):

* sufficiency (`normSufficient_of`, `AutomaticOrbits/NormalSufficient.lean`): the comparison
  `allInputs_automaticComparisonConclusion`, reset counting and, for powers, the
  `Supplements.PowerPhaseCylindersStatement`;
* necessity (`normNecessary_of_positions`, `AutomaticOrbits/NormalNecessary.lean`): the few-words lemma
  (`Transfer.polynomialResidueWordFinset_card_le`) and the product-law bias
  (`Automata.ProductWordBias`), with the positions statements for rational polynomials
  (`normPositionsRational_holds`), irrational polynomials (`normPositionsIrrational_holds`,
  Weyl via `PisotNumeration.caperW_mean_small`) and powers (`normPositionsPower_of`, the
  `Supplements.PowerResidueArcsStatement`);
* the two equivalent formulations of the tests (`normTestsLetters_holds`).

The prime windows use the proved prime number theorem in progressions
`Unconditional.primeNumberTheoremInProgressions` with modulus `1`
(`AutomaticOrbits/NormalPrimeWindow.lean`). `Supplements.PowerPhaseSingleStatement` enters only through the
proof of `Supplements.PowerResidueArcsStatement`.

# Theorem `b:aperiodic-orbit` and Theorem `b:z1-one-a`

* `aperiodicOrbitTuple_of`: `b:aperiodic-orbit` (a) (automatic tuples) from Proposition
  `b:fixed-dilation-correlation` (`FixedDilationCorrelationStatement`) and the
  two-ends approximation (`TwoEndsShiftStatement`); chain in
  `AutomaticOrbits/AperiodicAssembly.lean`. No GRH.
* `aperiodicOrbit_of`: `b:aperiodic-orbit` (a) and (b); for (b) the monomial
  estimate at genuine shifts `StrongMulShiftAperStatement`
  (`AutomaticOrbits/StrongMulShift.lean`, proved in `AutomaticOrbits/StrongMulAper.lean`),
  then closure and Stone–Weierstrass (`AutomaticOrbits/StrongMulAssembly.lean`).
* `zOneOneA_of_shift`: `b:z1-one-a` from `StrongMulShiftRateStatement` (proved in
  `AutomaticOrbits/StrongMulRate.lean`) by closure, linearity and Stone–Weierstrass.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: `b:automatic-normality`, from the two power statements
(`b:power-phase-cylinders`). -/
theorem automaticNormality_of (hcyl : Supplements.PowerPhaseCylindersStatement)
    (harcs : Supplements.PowerResidueArcsStatement) : AutomaticNormalityStatement :=
  automaticNormality_of_parts (normSufficient_of hcyl)
    (normNecessary_of_positions normPositionsRational_holds normPositionsIrrational_holds
      (normPositionsPower_of harcs))
    normTestsLetters_holds

/-- Paper: `b:automatic-normality`, from the corollary `b:power-phase-cylinders`. -/
theorem automaticNormality_of_corollary (h : Supplements.PowerCylindersCorollaryStatement) :
    AutomaticNormalityStatement :=
  automaticNormality_of h.1 h.2

/-- Paper: Theorem `b:automatic-normality` (normality criterion for automatic sequences along
admissible inputs, integers and primes). Without hypotheses:
`Supplements.powerCylindersCorollaryStatement_holds` is inserted. -/
theorem automaticNormalityStatement_holds : AutomaticNormalityStatement :=
  automaticNormality_of_corollary Supplements.powerCylindersCorollaryStatement_holds

/-- Paper: Theorem `b:aperiodic-orbit` (a): for a finite tuple of automatic sequences in
arbitrary integer bases, every fixed aperiodic bounded multiplicative `u`, every fixed `P` and
continuous `f`, `sup_{x, I} |∑_{n ∈ I} u(n) f(T^{P(n)}x)| = o(X)`. Inputs: the
`FixedDilationCorrelationStatement` and `TwoEndsShiftStatement`. -/
theorem aperiodicOrbitTuple_of (hFD : FixedDilationCorrelationStatement)
    (hTE : TwoEndsShiftStatement) :
    ∀ a : ℕ → ℂ, IsAutTupleImage a → PisotNumeration.CXStmtOrbQual a :=
  aperTuple_of hFD hTE

/-- Paper: Theorem `b:aperiodic-orbit`, both parts. Inputs:
`FixedDilationCorrelationStatement`, `TwoEndsShiftStatement`, and
`StrongMulShiftAperStatement` (monomials at genuine shifts, part (b)). The version without
hypotheses is in `AutomaticOrbits/AperiodicHolds.lean`. -/
theorem aperiodicOrbit_of (hFD : FixedDilationCorrelationStatement)
    (hTE : TwoEndsShiftStatement) (hsm : StrongMulShiftAperStatement) :
    AperiodicOrbitStatement :=
  ⟨aperTuple_of hFD hTE, strongMulAper_of (strongMulMonomialAper_of_shift hsm)⟩

/-- Paper: Theorem `b:z1-one-a`, from `StrongMulShiftRateStatement` (monomials at genuine
shifts, power saving). The version without hypotheses is in
`AutomaticOrbits/MainUnconditional.lean`. -/
theorem zOneOneA_of_shift (hsm : StrongMulShiftRateStatement) : ZOneOneAStatement :=
  zOneOneA_of (strongMulMonomialRate_of_shift hsm)

end GelfondSarnak.AutomaticOrbits
