import GelfondSarnak.AutomaticOrbits.OrbitCoreMain
import GelfondSarnak.AutomaticOrbits.OrbitCoreLevel
import GelfondSarnak.AutomaticOrbits.TwoEndsShift
import GelfondSarnak.AutomaticOrbits.HighCount
import GelfondSarnak.AutomaticOrbits.OrbitFinal

/-!
# The growing-cylinder power saving and the automatic orbit theorem

Paper, Theorem `thm:automatic-orbit` and Corollary `cor:automatic-rate`.

Proved without hypotheses:
* `zOneHigh_holds : ZOneHighStatement` (Lemma `b:z1-high`, module `HighCount`);
* `twoEndsShift_holds : TwoEndsShiftStatement` (§`b:two-ends`, module `TwoEndsShift`).

Proved from Proposition `b:z1-comparison` (`ZOneComparisonStatement`, proved as
`zOneComparison_holds` in `AutomaticOrbits/CompareFinal.lean`):
* `orbitCore_of : ZOneComparisonStatement → OrbitCoreStatement` (the growing-cylinder power
  saving of the proof of Theorem `thm:automatic-orbit`);
* `automaticRate_of_comparison : ZOneComparisonStatement → AutomaticRateStatement`
  (`cor:automatic-rate`);
* `automaticOrbit_of_comparison : ZOneComparisonStatement → AutomaticOrbitStatement`
  (`thm:automatic-orbit`).

Proof: `orbitCoreLevel_of` (module `OrbitCoreLevel`) proves the bound at fixed levels
`l_c` from `b:z1-comparison`, `TwoEndsShiftStatement`, `b:z1-cylinder`, `b:z1-pull` and
`a:grh-progression`; `orbitCore_of_level` (module `OrbitCoreMain`) chooses `V = X^θ`.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: the growing-cylinder power saving in the proof of Theorem `thm:automatic-orbit`,
from Proposition `b:z1-comparison`. -/
theorem orbitCore_of (h : ZOneComparisonStatement) : OrbitCoreStatement :=
  orbitCore_of_level (orbitCoreLevel_of h twoEndsShift_holds)

/-- Paper: Corollary `cor:automatic-rate`, from Proposition `b:z1-comparison`. -/
theorem automaticRate_of_comparison (h : ZOneComparisonStatement) : AutomaticRateStatement :=
  automaticRate_of_orbitCore (orbitCore_of h)

/-- Paper: Theorem `thm:automatic-orbit`, from Proposition `b:z1-comparison`. -/
theorem automaticOrbit_of_comparison (h : ZOneComparisonStatement) : AutomaticOrbitStatement :=
  automaticOrbit_of_orbitCore (orbitCore_of h)

end GelfondSarnak.AutomaticOrbits
