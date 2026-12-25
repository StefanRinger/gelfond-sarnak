import GelfondSarnak.PisotNumeration.CNegLowFinal
import GelfondSarnak.PisotNumeration.CNegCharB

/-!
# Case (B): Theorem c:pisot-character from the case-(B) arithmetic sampling

Paper, Theorem `c:pisot-character`, case (B) (full preperiod score `z_λ`): the proof combines
the four-test local theorem of case (B) (`cnegLocal_holds`, from Barge's weak finiteness; it
does not use `c:small-coefficients`) with the arithmetic sampling of case (B)
(`CNegSamplingStatement`, Proposition `c:arithmetic-sampling` for `z_λ`, whose proof in the
paper uses `c:small-coefficients` / `c:negative-frequency` for the negative heights).

`cneg_caseB_of_sampling` is this reduction. The case-(B) arithmetic sampling
`CNegSamplingStatement β` is proved as `cneg_sampling` in `PisotNumeration/CNegUFinal.lean`, and case (B)
of the theorem is `caseB_holds` there.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: c:pisot-character, case (B), from Barge's weak finiteness and the case-(B)
arithmetic sampling (c:arithmetic-sampling for the full preperiod score). The local theorem of
case (B) is `cnegLocal_holds`. -/
theorem cneg_caseB_of_sampling (hW : WeakFiniteness)
    (hSamp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CNegSamplingStatement β) :
    CCharCaseBStatement :=
  cneg_caseB_of (fun _ _ hP hint => cnegLocal_holds hW hP hint) hSamp

end GelfondSarnak.PisotNumeration
