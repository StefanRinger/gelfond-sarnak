import GelfondSarnak.AutomaticOrbits.CompareFinal
import GelfondSarnak.AutomaticOrbits.OrbitCoreFinal
import GelfondSarnak.AutomaticOrbits.TwoEndsShift
import GelfondSarnak.AutomaticOrbits.HighCount
import GelfondSarnak.AutomaticOrbits.PrimeMain
import GelfondSarnak.AutomaticOrbits.StrongMulFinal

/-!
# The theorems on automatic orbits and primes and `b:z1-one-a` without hypotheses

Proposition `b:z1-comparison` (`zOneComparison_holds`) is inserted into the conditional
theorems:

* Theorem `thm:automatic-orbit` and Corollary `cor:automatic-rate`
  (`automaticOrbit_of_comparison`, `automaticRate_of_comparison`);
* Theorem `thm:automatic-prime` and its rate `cor:automatic-prime-rate` (`automaticPrime_of`,
  `automaticPrimeRate_of`);
* Theorem `b:z1-one-a` (`zOneOneA_of_comparison`).

Theorem `b:aperiodic-orbit` follows from `fixedDilationCorrelation_holds` and
`twoEndsShift_holds`, see `AutomaticOrbits/AperiodicHolds.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: Theorem `thm:automatic-orbit`. -/
theorem automaticOrbit_holds : AutomaticOrbitStatement :=
  automaticOrbit_of_comparison zOneComparison_holds

/-- Paper: Corollary `cor:automatic-rate`. -/
theorem automaticRate_holds : AutomaticRateStatement :=
  automaticRate_of_comparison zOneComparison_holds

/-- Paper: Theorem `thm:automatic-prime`. -/
theorem automaticPrime_holds : AutomaticPrimeStatement :=
  automaticPrime_of zOneComparison_holds

/-- Paper: Corollary `cor:automatic-prime-rate`, the rate of Theorem `thm:automatic-prime`. -/
theorem automaticPrimeRate_holds : AutomaticPrimeRateStatement :=
  automaticPrimeRate_of zOneComparison_holds

/-- Paper: Theorem `b:z1-one-a` (strongly `q`-multiplicative functions). -/
theorem zOneOneA_holds : ZOneOneAStatement :=
  zOneOneA_of_comparison zOneComparison_holds

/-- Paper: Theorem `b:aperiodic-orbit`, from `b:fixed-dilation-correlation`. -/
theorem aperiodicOrbit_of_fixedDilation (h : FixedDilationCorrelationStatement) :
    AperiodicOrbitStatement :=
  aperiodicOrbit_of_dilation h twoEndsShift_holds

end GelfondSarnak.AutomaticOrbits
