module

public import GelfondSarnak.Local.OriginalTerminalContraction
public import GelfondSarnak.Local.OriginalUpperClosing
public import GelfondSarnak.Local.ConclusionQuantifiers

@[expose] public section

/-! # The complete nonlinear local theorem at its original explicit epsilon -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: b:local-window, b:sp-loc. For every degree at least two, the complete original local
theorem holds at the literal parameter-tree epsilon. All original upper and lower eliminations,
original offset marginals, arbitrary finite data masses and amplitudes are proved, and all constants
precede the digit weights. -/
theorem nonlinear_local_at_original_epsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) : LocalConclusionAtOriginalEpsilon fixed := by
  obtain ⟨c, K, hc, hK, hterminal⟩ := exists_original_terminal_contraction fixed hs
  apply localConclusionAtOriginalEpsilon_of_eventual fixed
    (finalMomentGain_pos hc (originalUpperMomentExponent_pos fixed))
    (originalUpperClosingConstant_pos fixed K fixed.badBound)
  filter_upwards [hterminal, eventually_original_local_from_terminal fixed hs,
    eventually_originalInputLength_pos fixed, eventually_originalUpper_radix fixed] with N hterm hclose hpos hQ
  intro grid weights hw count data hh amplitude hamp
  letI : MeasurableSpace (OriginalUpperHistory fixed N) := ⊤
  letI : MeasurableSingletonClass (OriginalUpperHistory fixed N) := ⟨fun _ => trivial⟩
  exact hclose grid weights count data hh amplitude hamp hpos hQ inferInstance inferInstance
    c K fixed.badBound hc hK.le fixed.badBound_pos.le
    (hterm grid weights hw count data hh hpos hQ inferInstance inferInstance)

/-- Paper: b:local-window. The complete nonlinear branch of the original full local target has no
unfinished analytic assumptions. -/
theorem nonlinear_local {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) : LocalConclusion shape fixed :=
  (nonlinear_local_at_original_epsilon fixed hs).toLocalConclusion

end GelfondSarnak.Local
