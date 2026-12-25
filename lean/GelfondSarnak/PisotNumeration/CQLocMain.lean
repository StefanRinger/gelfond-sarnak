import GelfondSarnak.PisotNumeration.CQLocSampling
import GelfondSarnak.PisotNumeration.CQLocChar
import GelfondSarnak.PisotNumeration.CLowFFinal
import GelfondSarnak.PisotNumeration.CQLocLocal

/-!
# Paired quadratic words: c:quadratic-character from c:quadratic-local

Paper, Theorem `c:quadratic-character` (`CQuadCharacterStatement`): the case-(P) inputs
(`clocLocal_holds`, `csmp4_arith_sampling`) handle `F = Z` and the positive-norm `F = S`; for
the negative-norm units `F = S` the paired sampling `c:quadratic-sampling` is proved
(`CQuadData.cqloc_sampling`), and `c:quadratic-local` follows from the paired lower
elimination (`cqloc_local_of_lowerElim`), so the only remaining input is the paired form of
Lemma `c:pisot-lower-elimination` (`CQLocLowerElimStatement`).

* `cqloc_negInputs_of_local`: `CQuadNegInputs` from `c:quadratic-local`;
* `cqloc_character_of_local`: `CQuadCharacterStatement` from `c:quadratic-local`;
* `cqloc_character_of_lowerElim`: `CQuadCharacterStatement` from the paired lower elimination.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- The inputs of the negative-norm case of c:quadratic-character, with c:quadratic-sampling
proved (`CQuadData.cqloc_sampling`) and c:quadratic-local as hypothesis. -/
theorem cqloc_negInputs_of_local
    (hloc : WeakFiniteness → ∀ q : CQuadData, q.σ = -1 → CQuadLocalStatement q.β) :
    CQuadNegInputs :=
  fun hW q hσ => ⟨hloc hW q hσ, q.cqloc_sampling hW hσ⟩

/-- Paper: Theorem c:quadratic-character, from the paired local theorem c:quadratic-local
for the negative-norm units (all other inputs are proved). -/
theorem cqloc_character_of_local
    (hloc : WeakFiniteness → ∀ q : CQuadData, q.σ = -1 → CQuadLocalStatement q.β) :
    CQuadCharacterStatement :=
  cqloc_character_of (fun hW β _ hP hint => clocLocal_holds hW hP hint)
    (fun hW β _ hP hint => csmp4_arith_sampling hW β hP hint) (cqloc_negInputs_of_local hloc)

/-- Paper: Theorem c:quadratic-character, from the paired form of c:pisot-lower-elimination
for the negative-norm units (all other inputs are proved). -/
theorem cqloc_character_of_lowerElim
    (hLE : WeakFiniteness → ∀ q : CQuadData, q.σ = -1 → CQLocLowerElimStatement q.β) :
    CQuadCharacterStatement :=
  cqloc_character_of_local fun hW q hσ =>
    cqloc_local_of_lowerElim q.isPisot (by rw [q.dimP_eq_two]) (hLE hW q hσ)

end GelfondSarnak.PisotNumeration
