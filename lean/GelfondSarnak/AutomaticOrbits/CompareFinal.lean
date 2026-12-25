import GelfondSarnak.AutomaticOrbits.ComparePreparationAll
import GelfondSarnak.AutomaticOrbits.CompareAffineScalarAll

/-!
# The end theorems

Paper, `b:z1-comparison`: the comparison on `Z_1` for the selected-base correlations and the
single active scalar character, without hypotheses.

* `zOneComparison_holds : ZOneComparisonStatement`: from the preparation
  `cmpSelPreparation_holds` (§`b:comparison-reduction`, §`b:affine-models`, both degrees) and the
  scalar clause `cmpScalarAffineBilinear_holds` (affine inputs; the polynomial inputs are covered
  inside `zOneComparison_of_preparation`).

Deviation from the paper's proof (the statement is the same): in degree one the template of the
local window theorem is the rescaled affine template `cmpAffineFixed` at the scale `N^{1/λ}`
with `λ ε₀ = 10⁻⁶`; it reproduces the paper's grid at `(ε₀, N)` exactly
(`appendices/integer-automata.tex`) and changes only the outer length, which none of the affine
tests sees.
-/

set_option autoImplicit false

namespace GelfondSarnak.AutomaticOrbits

/-- Paper: `b:z1-comparison`. -/
theorem zOneComparison_holds : ZOneComparisonStatement :=
  zOneComparison_of_preparation cmpSelPreparation_holds cmpScalarAffineBilinear_holds

end GelfondSarnak.AutomaticOrbits
