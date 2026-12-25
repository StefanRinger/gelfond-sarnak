import GelfondSarnak.AutomaticOrbits.PrimeShiftLevel
import GelfondSarnak.AutomaticOrbits.PrimeAssembly
import GelfondSarnak.AutomaticOrbits.PrimePrimitive
import GelfondSarnak.AutomaticOrbits.OrbitCylAut

/-!
# The theorem on automatic primes and its rate from Proposition `b:z1-comparison`

Paper, Theorem `thm:automatic-prime` and Corollary `cor:automatic-prime-rate`.
The only hypothesis is `ZOneComparisonStatement` (Proposition `b:z1-comparison`), proved as
`zOneComparison_holds` in `AutomaticOrbits/CompareFinal.lean`; the other inputs are proved and
inserted: the level estimate `primeShiftLevel_of`, the cylinder automaton
`autCylinder_holds`, the primitive progression means `autPrimitiveCylMeans_holds`, Dirichlet
GRH (`Unconditional.grhDirichlet`).
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: Corollary `cor:automatic-prime-rate`, from `b:z1-comparison`. -/
theorem automaticPrimeRate_of (hC : ZOneComparisonStatement) : AutomaticPrimeRateStatement :=
  automaticPrimeRate_of_level (primeShiftLevel_of hC) autCylinder_holds
    autPrimitiveCylMeans_holds

/-- Paper: Theorem `thm:automatic-prime`, from `b:z1-comparison`. -/
theorem automaticPrime_of (hC : ZOneComparisonStatement) : AutomaticPrimeStatement :=
  automaticPrime_of_level (primeShiftLevel_of hC) autCylinder_holds autPrimitiveCylMeans_holds

end GelfondSarnak.AutomaticOrbits
