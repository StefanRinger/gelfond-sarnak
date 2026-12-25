/- Adapted from `LambertDigits`: LargeHeightLogarithm.lean. Commit
c71cbfc0124c4b0a50bb669d94f092af56ac11f6; Apache-2.0. See THIRD_PARTY.md. -/
import GelfondSarnak.GRH.LogLocal
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible

/-!
# Normalized holomorphic logarithm branches

A branch value is prescribed at a given center. This permits selection
of the Euler-product logarithm in the number-theoretic application;
no use of the complex principal logarithm across a cut is hidden.
-/

set_option autoImplicit false

noncomputable section
open Set Metric

namespace GelfondSarnak.GRH

/-- Paper: a:grh-progression.
A nonvanishing holomorphic function on an open simply connected domain
has a holomorphic logarithm with any compatible prescribed value at one point. -/
theorem exists_holomorphicLog_normalized {G : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hUs : IsSimplyConnected U)
    (hG : DifferentiableOn ℂ G U) (hne : ∀ z ∈ U, G z ≠ 0)
    {c w₀ : ℂ} (hc : c ∈ U) (hw₀ : Complex.exp w₀ = G c) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
      EqOn (Complex.exp ∘ F) G U ∧ F c = w₀ := by
  have hzero : 0 ∉ G '' U := by
    rintro ⟨z, hz, hgz⟩
    exact hne z hz hgz
  obtain ⟨F, hFc, hFG⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hUs hU hG.continuousOn hzero
  have hFd := differentiableOn_logBranch hU hFc hG hFG
  refine ⟨fun z => F z + (w₀ - F c), hFd.add_const _, ?_, ?_⟩
  · intro z hz
    change Complex.exp (F z + (w₀ - F c)) = G z
    have hFz : Complex.exp (F z) = G z := hFG hz
    have hFcenter : Complex.exp (F c) = G c := hFG hc
    rw [Complex.exp_add, Complex.exp_sub, hFz, hw₀, hFcenter, div_self (hne c hc),
      mul_one]
  · simp only [← add_sub_assoc, add_sub_cancel_left]

/-- Paper: a:grh-progression.
Specialization to a disk, whose simple connectedness follows
from convexity. -/
theorem exists_holomorphicLog_ball {G : ℂ → ℂ} {c w₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hG : DifferentiableOn ℂ G (ball c R))
    (hne : ∀ z ∈ ball c R, G z ≠ 0) (hw₀ : Complex.exp w₀ = G c) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball c R) ∧
      EqOn (Complex.exp ∘ F) G (ball c R) ∧ F c = w₀ := by
  have hc : c ∈ ball c R := mem_ball_self hR
  letI : ContractibleSpace (ball c R) := (convex_ball c R).contractibleSpace ⟨c, hc⟩
  have hsimply : IsSimplyConnected (ball c R) := by
    change SimplyConnectedSpace (ball c R)
    infer_instance
  exact exists_holomorphicLog_normalized isOpen_ball hsimply hG hne hc hw₀

/-- Paper: a:grh-progression.
Two continuous logarithm branches on a connected domain agree
everywhere once they agree at one point. -/
theorem logBranch_unique {F H : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPreconnected U) (hF : ContinuousOn F U) (hH : ContinuousOn H U)
    (hexp : EqOn (Complex.exp ∘ F) (Complex.exp ∘ H) U)
    {c : ℂ} (hc : c ∈ U) (hcenter : F c = H c) : EqOn F H U := by
  apply Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hU hF hH ?_ hc hcenter
  intro z hz
  exact Subtype.ext (hexp hz)


end GelfondSarnak.GRH
