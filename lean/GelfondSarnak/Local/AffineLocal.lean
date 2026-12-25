module

public import GelfondSarnak.Local.AffineTerminalContraction
public import GelfondSarnak.Local.AffineOriginalClosing
public import GelfondSarnak.Local.ConclusionQuantifiers

@[expose] public section

/-! # The complete affine local theorem at its original explicit epsilon -/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: b:local-window, b:sp-loc. For degree one, the complete original local theorem holds at
the prescribed affine epsilon. The actual original Q^200 laws are used simultaneously for upper
elimination and every lower offset marginal. All constants precede the weights, original finite data
spaces and allowed amplitudes. -/
theorem affine_local_at_original_epsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) : LocalConclusionAtOriginalEpsilon fixed := by
  obtain ⟨c, K, hc, hK, hterminal⟩ := exists_affine_terminal_contraction fixed hs
  apply localConclusionAtOriginalEpsilon_of_eventual fixed
    (finalMomentGain_pos hc (pow_pos (by decide : 0 < 2) (originalUpperDirections fixed 0)))
    (affineOriginalClosingConstant_pos fixed K fixed.badBound)
  filter_upwards [hterminal, eventually_affine_local_from_terminal fixed hs,
    eventually_originalUpper_radix fixed, eventually_original_lower_lt_upper fixed,
    eventually_ge_atTop (1 : ℝ)] with N hterm hclose hQ hheight hN
  intro grid weights hw count data hh amplitude hamp
  have hfallback := originalUpperFallback_mem grid (hheight grid fixed.reference.2.1)
  exact hclose hN grid weights count data hh amplitude hamp hQ hfallback
    c K fixed.badBound hc hK.le fixed.badBound_pos.le
    (hterm grid weights hw count data hh (fun i hi => (hh.2.1 i hi).2) hQ hfallback)

/-- Paper: b:local-window. The complete affine branch of the
original full local target has no unfinished analytic assumptions. -/
theorem affine_local {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) : LocalConclusion shape fixed :=
  (affine_local_at_original_epsilon fixed hs).toLocalConclusion

end GelfondSarnak.Local
