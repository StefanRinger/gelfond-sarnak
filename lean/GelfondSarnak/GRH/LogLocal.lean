/- Adapted from `LambertDigits`: LargeHeightLogLocal.lean. Commit
c71cbfc0124c4b0a50bb669d94f092af56ac11f6; Apache-2.0. See THIRD_PARTY.md. -/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith

/-!
# Holomorphy of a continuous logarithm branch

Mathlib's topological covering /-- Paper: a:grh-progression, an analytic or arithmetic proof
component. -/ theorem initially gives a continuous branch. The local result established here
supplies exactly the holomorphy needed for the Borel–Carathéodory application.
-/

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped Topology

namespace GelfondSarnak.GRH

/-- Paper: a:grh-progression.
A continuous logarithm of a holomorphic function is holomorphic.
Locally, the branch is reduced to the principal branch near 1. -/
theorem differentiableAt_logBranch {F G : ℂ → ℂ} {z : ℂ}
    (hF : ContinuousAt F z) (hG : DifferentiableAt ℂ G z)
    (hFG : ∀ᶠ w in 𝓝 z, Complex.exp (F w) = G w) :
    DifferentiableAt ℂ F z := by
  have hFGz : Complex.exp (F z) = G z := hFG.self_of_nhds
  have hGz : G z ≠ 0 := by rw [← hFGz]; exact Complex.exp_ne_zero _
  have hnear : ∀ᶠ w in 𝓝 z, ‖F w - F z‖ < Real.pi := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp hF) Real.pi Real.pi_pos
  have heq : F =ᶠ[𝓝 z] (fun w => Complex.log (G w / G z) + F z) := by
    filter_upwards [hnear, hFG] with w hw hww
    have him : |(F w - F z).im| < Real.pi :=
      (Complex.abs_im_le_norm _).trans_lt hw
    have hlog := Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le
    rw [Complex.exp_sub, hww, hFGz] at hlog
    rw [hlog, sub_add_cancel]
  have hdiv : DifferentiableAt ℂ (fun w => G w / G z) z := hG.div_const _
  have hslit : G z / G z ∈ Complex.slitPlane := by simp [hGz]
  exact ((hdiv.clog hslit).add_const (F z)).congr_of_eventuallyEq heq

/-- Paper: a:grh-progression.
The local statement on an open domain. -/
theorem differentiableOn_logBranch {F G : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ContinuousOn F U) (hG : DifferentiableOn ℂ G U)
    (hFG : EqOn (Complex.exp ∘ F) G U) :
    DifferentiableOn ℂ F U := by
  intro z hz
  have hmem : U ∈ 𝓝 z := hU.mem_nhds hz
  have hFG' : ∀ᶠ w in 𝓝 z, Complex.exp (F w) = G w := by
    filter_upwards [hmem] with w hw
    exact hFG hw
  exact (differentiableAt_logBranch (hF.continuousAt hmem)
    ((hG z hz).differentiableAt hmem) hFG').differentiableWithinAt


end GelfondSarnak.GRH
