import GelfondSarnak.AutomaticOrbits.AperiodicTuple
import GelfondSarnak.AutomaticOrbits.AperiodicCore
import GelfondSarnak.AutomaticOrbits.AperiodicProduct
import GelfondSarnak.AutomaticOrbits.AperiodicBalanced
import GelfondSarnak.AutomaticOrbits.AperiodicStructured
import GelfondSarnak.AutomaticOrbits.OrbitBase

/-!
# Theorem `b:aperiodic-orbit` (a) for automatic tuples

Paper: Theorem `b:aperiodic-orbit` for a finite tuple of automatic sequences in arbitrary
integer bases. Chain (proof of `b:aperiodic-orbit`, "Passing to the system"):

`aperTuple_of_core` (class decomposition `orbitClassDecomp_holds`, small
representatives, uniform approximation) ← `aperCore_of_product` (expansion of the cylinder in
products of indicator automata) ← `aperProduct_of` (telescoping) ← `aperBalanced_of`
(`FixedDilationCorrelationStatement`, Kátai) and `aperStructured_of` (`TwoEndsShiftStatement`,
aperiodicity). No GRH is used.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open GelfondSarnak.PisotNumeration

/-- Paper: Theorem `b:aperiodic-orbit` (a) (finite tuples of automatic sequences in arbitrary
integer bases), from Proposition `b:fixed-dilation-correlation` and the two-ends
approximation of §`b:two-ends`. -/
theorem aperTuple_of (hFD : FixedDilationCorrelationStatement) (hTE : TwoEndsShiftStatement) :
    ∀ a : ℕ → ℂ, IsAutTupleImage a → CXStmtOrbQual a :=
  aperTuple_of_core orbitClassDecomp_holds
    (aperCore_of_product (aperProduct_of (aperBalanced_of hFD) (aperStructured_of hTE)))

end GelfondSarnak.AutomaticOrbits
