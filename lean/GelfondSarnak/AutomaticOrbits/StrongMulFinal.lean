import GelfondSarnak.AutomaticOrbits.StrongMulAper
import GelfondSarnak.AutomaticOrbits.NormalFinal

/-!
# End theorems for `b:z1-one-a` and Theorem `b:aperiodic-orbit`

Paper: Theorem `b:z1-one-a` (`appendices/integer-automata.tex`) and Theorem
`b:aperiodic-orbit` (proof in `appendices/integer-fixed.tex`, part (b)).

Assembly with the reductions (`AutomaticOrbits/NormalFinal.lean`, `AperiodicAssembly.lean`,
`StrongMulAssembly.lean`, `StrongMulShift.lean`):

* `zOneOneA_of_comparison : ZOneComparisonStatement → ZOneOneAStatement`:
  `zOneOneA_of_shift` with `strongMulShiftRate_of` (`AutomaticOrbits/StrongMulRate.lean`; proved
  Dirichlet GRH inserted there).
* `aperiodicOrbitStrongMul_of : FixedDilationCorrelationStatement → `b:aperiodic-orbit` (b)`:
  `strongMulAper_of` with `strongMulShiftAper_of` (`AutomaticOrbits/StrongMulAper.lean`; no GRH).
* `aperiodicOrbit_of_dilation : FixedDilationCorrelationStatement → TwoEndsShiftStatement →
  AperiodicOrbitStatement`: `aperiodicOrbit_of` with `strongMulShiftAper_of`.

The theorems without hypotheses are in `MainUnconditional.lean` and `AperiodicHolds.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: Theorem `b:z1-one-a` (strongly multiplicative digit functions), from the
translation-uniform comparison `b:z1-comparison` (`ZOneComparisonStatement`) and the
proved Dirichlet GRH. -/
theorem zOneOneA_of_comparison (hC : ZOneComparisonStatement) : ZOneOneAStatement :=
  zOneOneA_of_shift (strongMulShiftRate_of hC)

/-- Paper: Theorem `b:aperiodic-orbit` (b): a single bounded strongly `q`-multiplicative
sequence, from Proposition `b:fixed-dilation-correlation`
(`FixedDilationCorrelationStatement`) and Lemma `a:katai`; no GRH. -/
theorem aperiodicOrbitStrongMul_of (hF : FixedDilationCorrelationStatement) :
    ∀ q : ℕ, 2 ≤ q → ∀ g : ℕ → ℂ, Morphic.BoundedSeq g → StronglyQMultiplicative q g →
      PisotNumeration.CXStmtOrbQual g :=
  strongMulAper_of (strongMulMonomialAper_of_shift (strongMulShiftAper_of hF))

/-- Paper: Theorem `b:aperiodic-orbit`, both parts, from Proposition
`b:fixed-dilation-correlation` and the two-ends approximation
`TwoEndsShiftStatement`. -/
theorem aperiodicOrbit_of_dilation (hF : FixedDilationCorrelationStatement)
    (hTE : TwoEndsShiftStatement) : AperiodicOrbitStatement :=
  aperiodicOrbit_of hF hTE (strongMulShiftAper_of hF)

end GelfondSarnak.AutomaticOrbits
