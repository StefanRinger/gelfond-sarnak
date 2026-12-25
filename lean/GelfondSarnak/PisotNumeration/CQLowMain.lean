import GelfondSarnak.PisotNumeration.CQLowFinal
import GelfondSarnak.PisotNumeration.CQLocMain

/-!
# Paired lower elimination: Theorem c:quadratic-character

Paper, Theorem `c:quadratic-character` (`CQuadCharacterStatement`), from Barge's weak
finiteness: all inputs of `cqloc_character_of_lowerElim` are proved, the last one being the
paired form of c:pisot-lower-elimination for the negative-norm units
(`CQuadData.cqloc_lowerElim`, `cqlow_lowerElim_neg`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: c:pisot-lower-elimination in the paired form used by c:quadratic-local, for all
quadratic units of norm `−1`, from Barge's weak finiteness. -/
theorem cqlow_lowerElim_neg :
    WeakFiniteness → ∀ q : CQuadData, q.σ = -1 → CQLocLowerElimStatement q.β :=
  fun hW q h => q.cqloc_lowerElim hW h

/-- Paper: Theorem c:quadratic-character. -/
theorem quadraticCharacter_holds : CQuadCharacterStatement :=
  cqloc_character_of_lowerElim (fun hW q h => q.cqloc_lowerElim hW h)

end GelfondSarnak.PisotNumeration
