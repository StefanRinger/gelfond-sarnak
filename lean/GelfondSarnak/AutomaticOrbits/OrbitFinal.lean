import GelfondSarnak.AutomaticOrbits.PrimeMain
import GelfondSarnak.AutomaticOrbits.OrbitAssembly
import GelfondSarnak.AutomaticOrbits.OrbitBase
import GelfondSarnak.AutomaticOrbits.OrbitIntConv
import GelfondSarnak.AutomaticOrbits.EncodeTuple
import GelfondSarnak.AutomaticOrbits.OrbitCylinder

/-!
# The automatic orbit theorems from the comparison statements

Paper, Theorems `thm:automatic-orbit`, `thm:automatic-prime` and Corollaries
`cor:automatic-rate`, `cor:automatic-prime-rate`, with the auxiliary statements of
`AutomaticOrbits/Statements.lean`.

Proved without hypotheses:
* `autNormalForm_holds : AutNormalFormStatement`
* `autCylinder_holds : AutCylinderStatement`
* `autPrimitiveCylMeans_holds : AutPrimitiveCylMeansStatement`
* `integerConversion_holds : IntegerConversionStatement`
* `autTupleEncoding_holds : AutTupleEncodingStatement`
* `zOneCylinder_holds : ZOneCylinderStatement`
* `orbitClassDecomp_holds : OrbitClassDecompStatement` (intermediate statement)

Proved from `ZOneComparisonStatement` (Proposition `b:z1-comparison`, proved as
`zOneComparison_holds` in `AutomaticOrbits/CompareFinal.lean`):
* `automaticPrime_of (hC : ZOneComparisonStatement) : AutomaticPrimeStatement`
* `automaticPrimeRate_of (hC : ZOneComparisonStatement) : AutomaticPrimeRateStatement`

Proved from the intermediate statement `OrbitCoreStatement` (the growing-cylinder power
saving, `orbitCore_of` in `AutomaticOrbits/OrbitCoreFinal.lean`; its proof in the paper uses
`b:z1-comparison`, `b:z1-cylinder`, `b:z1-pull`, the two-ends approximation and
`a:grh-progression`):
* `automaticRate_of_orbitCore (hCore : OrbitCoreStatement) : AutomaticRateStatement`
* `automaticOrbit_of_orbitCore (hCore : OrbitCoreStatement) : AutomaticOrbitStatement`

The theorems without hypotheses are in `AutomaticOrbits/MainUnconditional.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: Corollary `cor:automatic-rate`, from the growing-cylinder power saving
`OrbitCoreStatement` and the class decomposition. -/
theorem automaticRate_of_orbitCore (hCore : OrbitCoreStatement) : AutomaticRateStatement :=
  automaticRate_of_core orbitClassDecomp_holds hCore

/-- Paper: Theorem `thm:automatic-orbit`, from `OrbitCoreStatement`. -/
theorem automaticOrbit_of_orbitCore (hCore : OrbitCoreStatement) : AutomaticOrbitStatement :=
  automaticOrbit_of_rate (automaticRate_of_orbitCore hCore)

end GelfondSarnak.AutomaticOrbits
