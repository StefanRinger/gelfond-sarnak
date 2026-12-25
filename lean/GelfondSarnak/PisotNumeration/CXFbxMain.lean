import GelfondSarnak.PisotNumeration.CXFbxNegF

/-!
# The centred comparison of the complete preperiod

Paper, Theorem `c:full-automata`, (c:full-centred) ("Theorem `c:matrix-cube` and weight
transfer give, uniformly in shifts, intervals, progressions and twists, (c:full-centred)"):

* `cxfcm_comparison_of_sampling`: the centred comparison `CXFcmStatement` from the case-(B)
  sampling for window systems with the positive and the negative target.

The path bounds of both centred halves are `cxfbx_posPath` and `cxfbx_negPath`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: Theorem `c:full-automata`, (c:full-centred), from the case-(B) sampling for window
systems with the two targets (the positive retained entry and the negative retained entry of
c:negative-window). -/
theorem cxfcm_comparison_of_sampling (hW : WeakFiniteness) (_hS : CSmallCoefficientsStatement)
    (hSP : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFcmSampStatement β cxfcmRepP)
    (hSN : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFcmSampStatement β cxfcmRepN) : CXFcmStatement :=
  cxfcm_comparison_of_paths hW hSP hSN cxfbx_posPath cxfbx_negPath

end GelfondSarnak.PisotNumeration
