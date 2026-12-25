import GelfondSarnak.PisotNumeration.CFLocLocal
import GelfondSarnak.PisotNumeration.CFLocSel

/-!
# The centred lower elimination and the centred local theorem from c:matrix-cube

Paper, Appendix `pisot.tex`: Lemma `c:pisot-lower-elimination` and Theorem `c:pisot-local`,
case (P), in the centred finite-state case used by the proof of Proposition
`c:finite-state-comparison`, from Barge's weak finiteness and Theorem `c:matrix-cube`
(`CMatCubeTheorem`, a hypothesis here, proved as `cmat_cube_theorem` in `PisotNumeration/CMatKFinal.lean`).
No GRH.

* `CFLocTheorem`: the centred local theorem for all nonintegral Pisot numbers;
* `cfloc_theorem : CMatCubeTheorem → CFLocTheorem`;
* `cfloc_lowerElim_of_cmatCube`: the centred lower elimination from `CMatCubeTheorem`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: c:pisot-local with a retained centred automaton entry (`CFLocStatement`), as a
proposition over all nonintegral Pisot numbers, with Barge's weak finiteness as the only
hypothesis. -/
def CFLocTheorem : Prop :=
  WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    CFLocStatement β

/-- Paper: c:pisot-lower-elimination, centred finite-state case, from c:matrix-cube. -/
theorem cfloc_lowerElim_of_cmatCube (hcube : CMatCubeTheorem) (hW : WeakFiniteness) (β : ℝ)
    [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hβ : ∀ m : ℤ, β ≠ m) :
    CFLocLowerElimStatement β :=
  cfloc_lowerElim hW hP (fun n h => hβ n h.symm) (cfloc_can_of_theorem hcube hW β hP hβ)

/-- Paper: c:pisot-local, case (P), with a retained centred automaton entry (the centred
local theorem used in the proof of c:finite-state-comparison), from c:matrix-cube
(`CMatCubeTheorem`) and c:upper-tree (`upperTree_holds`). -/
theorem cfloc_theorem (hcube : CMatCubeTheorem) : CFLocTheorem := by
  intro hW β _ hP hβ
  exact cflocLocal_holds hW hP (fun n h => hβ n h.symm) (cfloc_can_of_theorem hcube hW β hP hβ)

end GelfondSarnak.PisotNumeration
