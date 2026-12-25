import GelfondSarnak.PisotNumeration.CFOrbTFinal
import GelfondSarnak.PisotNumeration.CFCmSFinal

/-!
# Theorem C, part (ii): case 1 assembled

Paper, `master:C` (ii) for case 1 of Theorem `c:finite-state-orbit` (a fixed automaton on the
genuine nonnegative greedy digits of `v/c`, read in either direction, `β` a nonintegral Pisot
number, `c ∈ ℚ(β)`, `c > 0`). The comparison `c:finite-state-comparison` (`cfcmp_comparison`,
`cfcmp_qual_holds`) and the finite tail `c:finite-tail` (`cfOrbFiniteTail_holds`) are proved, so
the power part depends only on Barge's weak finiteness and Dirichlet GRH, and the qualitative
part only on weak finiteness.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: c:finite-state-orbit, case 1, power part (μ and λ, fixed cylinders), under
Barge's weak finiteness and Dirichlet GRH. -/
theorem finiteStateOrbitCase1_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) : FiniteStateOrbitCase1 :=
  finiteStateOrbitCase1_of_cmp hW hGRH (cfcmp_comparison hW)

/-- Paper: c:finite-state-orbit, case 1, qualitative part (bounded multiplicative weights
with mean zero on every fixed progression, continuous observables), under Barge's weak
finiteness only; no GRH. -/
theorem finiteStateOrbitQualCase1_holds (hW : WeakFiniteness) : FiniteStateOrbitQualCase1 :=
  finiteStateOrbitQualCase1_of_cmp hW (cfcmp_qual_holds hW)

end GelfondSarnak.PisotNumeration
