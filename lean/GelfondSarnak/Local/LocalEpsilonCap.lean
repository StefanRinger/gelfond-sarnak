import GelfondSarnak.Local.RootTestCapTransport
import GelfondSarnak.Local.NonlinearLocal
import GelfondSarnak.Local.AffineSmallerEpsilon
import GelfondSarnak.Transfer.PolynomialRows.LocalEpsilonControl

/-! # An actual admissible local epsilon below any positive cap

The original fixed parameters and all four original tests are retained.
The nonlinear branch uses the original local theorem after capping only
its internal root-test exponent, then transports its conclusion back.
The affine branch uses the actual smaller-epsilon original construction.
No assertion identifies the nonlinear choice with the old numeric min.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.Local
open Parameters Targets Transfer

/-- Paper: b:local-window, b:mb-parameters, b:sp-powerscales. For every original fixed local datum
and every additional positive cap, there is an actual positive epsilon below that cap at which the
complete original local conclusion holds. All constants and the natural threshold precede every
digit weight, grid, original finite measure and amplitude. In the nonlinear case the epsilon is
chosen anew below the cap; it is not the minimum of the previous epsilon and the cap. -/
theorem exists_local_epsilon_le_cap {shape : LocalShape} (fixed : LocalFixed shape)
    {cap : ℝ} (hcap : 0 < cap) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ cap ∧
      LocalConclusionAtEpsilon fixed epsilon := by
  by_cases hs : shape.degree = 1
  · obtain ⟨hepsilon, hbound, hlocal⟩ := affine_local_at_capped_epsilon fixed hs hcap
    exact ⟨min (localEpsilon fixed) cap, hepsilon, hbound, hlocal⟩
  · let capped := withLocalTestCap fixed cap hcap
    have hdegree : 2 ≤ shape.degree := by have := shape.degree_pos; omega
    refine ⟨localEpsilon capped, localEpsilon_pos capped, ?_, ?_⟩
    · exact (PolynomialRows.localEpsilon_le_testPower capped hdegree).trans (min_le_right _ _)
    · exact localConclusionAtEpsilon_of_testCap fixed hcap
        (nonlinear_local_at_original_epsilon capped hdegree)

end GelfondSarnak.Local
