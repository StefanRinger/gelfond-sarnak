module

public import GelfondSarnak.Local.AffineLocal
public import GelfondSarnak.Local.NonlinearLocal

@[expose] public section

/-! # The local window theorem -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local
open Parameters Targets

/-- Paper: b:local-window, b:sp-loc. The complete local multigrid theorem holds at its original
explicitly constructed epsilon, uniformly over all digit weights, original finite data measures,
grids and allowed amplitudes. Both degree regimes are proved from the original four tests, with no
remaining analytic input assumption. -/
theorem local_at_original_epsilon {shape : LocalShape} (fixed : LocalFixed shape) :
    LocalConclusionAtOriginalEpsilon fixed := by
  by_cases hs : shape.degree = 1
  · exact affine_local_at_original_epsilon fixed hs
  · exact nonlinear_local_at_original_epsilon fixed (by have := shape.degree_pos; omega)

/-- Paper: b:local-window, b:sp-loc. The complete original local target, with all constants and the
threshold before all weights and finite data, follows without any unfinished assumptions. -/
theorem local_theorem {shape : LocalShape} (fixed : LocalFixed shape) :
    LocalConclusion shape fixed :=
  (local_at_original_epsilon fixed).toLocalConclusion

end GelfondSarnak.Local
