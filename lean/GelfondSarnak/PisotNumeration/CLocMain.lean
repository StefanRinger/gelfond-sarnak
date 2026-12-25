import GelfondSarnak.PisotNumeration.CLocLocal
import GelfondSarnak.PisotNumeration.CLocUnit
import GelfondSarnak.PisotNumeration.CLocCancel
import GelfondSarnak.Pisot.ParamCount

/-!
# C:pisot-local from c:pisot-lower-elimination (case (P))

Paper, c:pisot-local: the four-test local theorem follows from the upper tree
(`upperTree_holds`) and the lower elimination; the lower elimination reduces to
unit-modulus discarded factors (`cloc_lowerElim_of_unit`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper, c:pisot-local (P), conditional on c:pisot-lower-elimination, for a nonintegral
Pisot number. -/
theorem cloc_local_main (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β)
    (hLE : CLocLowerElimStatement β) : CLocLocalStatement β :=
  cloc_local_of_lowerElim hP (two_le_dimP hint) hLE

/-- Paper, c:pisot-local (P), conditional on the unit-modulus case of
c:pisot-lower-elimination. -/
theorem cloc_local_main_unit (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β)
    (hLE : CLocLowerElimUnitStatement β) : CLocLocalStatement β :=
  cloc_local_main hP hint (cloc_lowerElim_of_unit hLE)

end GelfondSarnak.PisotNumeration
