import GelfondSarnak.AutomaticOrbits.OrbitPowerAssembly
import GelfondSarnak.AutomaticOrbits.CompareFinal

/-!
# The power saving with progressions and twists without hypotheses

Proposition `b:z1-comparison` (`zOneComparison_holds`) inserted into
`automaticOrbitPower_of` (module `OrbitPowerAssembly`).

* `automaticOrbitPower_holds : AutomaticOrbitPowerStatement`: Theorem C (ii), form
  `CXStmtOrbPower`, for tuples of automatic sequences in arbitrary integer bases: fixed
  cylinders, `u ∈ {μ, λ}`, arbitrary progressions and real twists of degree `≤ k`, uniformly in
  `x ∈ X_a`.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: `AutomaticOrbitPowerStatement` (Theorem C (ii), `eq:main-pisot-orbit`, for
tuples of automatic sequences; the cylinder case of Corollary `cor:automatic-rate` with
progressions and twists). -/
theorem automaticOrbitPower_holds : AutomaticOrbitPowerStatement :=
  automaticOrbitPower_of zOneComparison_holds

end GelfondSarnak.AutomaticOrbits
