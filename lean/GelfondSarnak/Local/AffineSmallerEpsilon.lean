import GelfondSarnak.Local.AffineEpsilonTerminalContraction
import GelfondSarnak.Local.AffineEpsilonClosing
import GelfondSarnak.Local.ConclusionQuantifiers

/-! # The full affine local theorem at every smaller positive epsilon

The original radices and intervals use the supplied epsilon throughout.
All height, direction and population caps are recomputed before the
scale. The original four tests imply the actual terminal estimate and
the complete local conclusion, without an additional analytic premise.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Filter

namespace GelfondSarnak.Local
open Parameters Targets Probability

/-- Paper: b:local-window, b:sp-loc, b:sp-powerscales. The full affine local conclusion holds at
each smaller fixed positive epsilon. The actual original intervals, Q^200 draws, all original data
measures, four tests and allowed amplitudes are preserved. Constants may depend on the supplied
epsilon and precede the scale, weights and every varying original datum. -/
theorem affine_local_at_smaller_epsilon {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : shape.degree = 1) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hsmaller : epsilon ≤ localEpsilon fixed) :
    LocalConclusionAtEpsilon fixed epsilon := by
  obtain ⟨c, K, hc, hK, hterminal⟩ :=
    exists_affine_terminal_contraction_atEpsilon fixed hs hepsilon hsmaller
  apply localConclusionAtEpsilon_of_eventual fixed hepsilon
    (finalMomentGain_pos hc
      (pow_pos (by decide : 0 < 2) (affineDirectionsAtEpsilon fixed epsilon)))
    (affineClosingConstantAtEpsilon_pos fixed epsilon K fixed.badBound)
  · filter_upwards [eventual_local_radix_bounds_atEpsilon fixed hepsilon] with N hradix
    intro a
    exact (hradix.2 a).2.2
  · filter_upwards [hterminal,
      eventually_affine_local_from_terminal_atEpsilon fixed hs hepsilon hsmaller,
      eventually_localRadix_ge_atEpsilon fixed hepsilon 4,
      eventually_original_lower_lt_upper_atEpsilon fixed hepsilon hsmaller,
      eventually_ge_atTop (1 : ℝ)] with N hterm hclose hQ hheight hN
    intro grid weights hw count data hh amplitude hamp
    have hfallback := originalUpperFallback_mem grid (hheight grid fixed.reference.2.1)
    exact hclose hN grid weights count data hh amplitude hamp hQ hfallback
      c K fixed.badBound hc hK.le fixed.badBound_pos.le
      (hterm grid weights hw count data hh (fun i hi => (hh.2.1 i hi).2) hQ hfallback)

/-- Paper: b:sp-powerscales. A fixed additional positive
epsilon cap is now applied to the actual complete affine local theorem,
including all of its unchanged original hypotheses and quantifiers. -/
theorem affine_local_at_capped_epsilon {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : shape.degree = 1) {cap : ℝ} (hcap : 0 < cap) :
    0 < min (localEpsilon fixed) cap ∧
      min (localEpsilon fixed) cap ≤ cap ∧
      LocalConclusionAtEpsilon fixed (min (localEpsilon fixed) cap) := by
  have hepsilon : 0 < min (localEpsilon fixed) cap := lt_min (localEpsilon_pos fixed) hcap
  exact ⟨hepsilon, min_le_right _ _,
    affine_local_at_smaller_epsilon fixed hs hepsilon (min_le_left _ _)⟩

end GelfondSarnak.Local
