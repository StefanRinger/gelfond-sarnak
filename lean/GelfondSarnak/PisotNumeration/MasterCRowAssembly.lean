import GelfondSarnak.PisotNumeration.CCharMain
import GelfondSarnak.PisotNumeration.CLowFFinal
import GelfondSarnak.PisotNumeration.CSmp4Final
import GelfondSarnak.PisotNumeration.CRankMain
import GelfondSarnak.PisotNumeration.CQuadMain

/-!
# Theorem C (i): the Pisot row, the rank row and the quadratic rows of positive norm

Paper, Theorem `master:C`, part (i). The case-(P) character theorem
`c:pisot-character` (`PisotNumeration/CCharMain.lean`) has two hypotheses:

* the four-test local theorem `c:pisot-local` (`CLocLocalStatement`), proved as
  `clocLocal_holds` (with `c:pisot-lower-elimination`, `c:upper-tree` and `c:cube`);
* the arithmetic sampling `c:arithmetic-sampling` (`CArithSamplingStatement`), proved as
  `csmp4_arith_sampling`.

Both use only `WeakFiniteness` (Barge 2018, Corollary 17). This file inserts them in the Pisot row
(`MasterCRowOne`), in the rank row (`c:rank-character`) and in the quadratic rows
(`c:quadratic-character`) for `F = Z` and for `F = S` with norm `+1`. The case `F = S` with norm
`-1` is `quadraticCharacter_holds` in `PisotNumeration/CQLowMain.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper, Theorem `master:C` (i), Pisot row (`c:pisot-character`, case (P)). -/
theorem masterCRowOne_holds : MasterCRowOne :=
  cchar_masterCRowOne (fun hW _ _ hP hint => clocLocal_holds hW hP hint)
    (fun hW => csmp4_arith_sampling hW)

/-- Paper, Theorem `c:rank-character`. -/
theorem rankCharacter_holds : CRankStatement :=
  crank_character (fun hW _ _ hP hint => clocLocal_holds hW hP hint)
    (fun hW => csmp4_arith_sampling hW)

/-- Paper, Theorem `c:quadratic-character`, for `F = Z` (both norms) and for `F = S` with
norm `+1`. -/
theorem quadraticCharacter_holds_ZorPos :
    WeakFiniteness → ∀ (q : CQuadData) (F : CQuadScore), (F = .Z ∨ q.σ = 1) →
      ∀ (P : Polynomial ℚ), IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∀ J : Finset ℕ, J.Nonempty → (P.natDegree = 1 → J.card = 1) → ∀ k : ℕ,
        CCharScoreBound (cquadScore q.β F) (cquadDF q F) P J k :=
  cquad_character_of (fun hW _ _ hP hint => clocLocal_holds hW hP hint)
    (fun hW => csmp4_arith_sampling hW)

end GelfondSarnak.PisotNumeration
