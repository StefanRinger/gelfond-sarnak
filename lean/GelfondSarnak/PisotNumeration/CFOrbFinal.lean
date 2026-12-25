import GelfondSarnak.PisotNumeration.CFOrbMain
import GelfondSarnak.PisotNumeration.CFOrbQual

/-!
# Theorem `c:finite-state-orbit`, case 1, from Lemma `c:finite-tail`

Paper, Theorem `c:finite-state-orbit` (appendix `pisot`), case 1 (a fixed automaton on the
genuine nonnegative greedy digits of `v/c`, either reading direction, nonintegral Pisot `β`,
`c ∈ ℚ(β)`, `c > 0`), power part (under `GRHDirichlet`) and qualitative part (no GRH), from
Barge's weak finiteness, the comparison statements of `CFCmpStatement`,
`CFCmpQualStatement` and Lemma `c:finite-tail` for the product-machine rule
(`CFOrbFiniteTail`). All other steps of the paper proof are proved: the polynomial-twist and
mean-zero constant case, the density over shifts, the cylinder approximation, the three-term
split, `c:marker-failure`, `c:ray-tori`, the smoothing at `H ≍ X^ε` and at fixed
levels, `a:polynomial-twist` on progressions and `ccost:aperiodic-phase`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: c:finite-state-orbit, case 1, power part. -/
theorem finiteStateOrbitCase1_of_tail (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    (hCmp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CFCmpStatement β)
    (hTail : CFOrbFiniteTail) : FiniteStateOrbitCase1 :=
  finiteStateOrbitCase1_of_orbitSum hW hGRH hCmp (cfOrb_orbitSum_of hW hGRH hTail)

/-- Paper: c:finite-state-orbit, case 1, qualitative part (no GRH). -/
theorem finiteStateOrbitQualCase1_of_tail (hW : WeakFiniteness)
    (hCmpQ : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CFCmpQualStatement β)
    (hTail : CFOrbFiniteTail) : FiniteStateOrbitQualCase1 :=
  finiteStateOrbitQualCase1_of_orbitSum hW hCmpQ (cfOrb_orbitSumQual_of hW hTail)

end GelfondSarnak.PisotNumeration
