import GelfondSarnak.Local.AffineEpsilonPopulationMarginals
import GelfondSarnak.Local.AffineStaticPopulation
import GelfondSarnak.Local.AffineEpsilonTerminal

/-! # Static original affine weights and terminal bounds at a supplied epsilon

The original mask signs are independent of all pair draws. The actual
terminal interval product is bounded before restricting its original
measure to any good event.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical

namespace GelfondSarnak.Local
open Parameters Targets

/-- Paper: b:sp-lowform. Every retained affine weight is
the same fixed signed original weight across the entire measure at the
supplied epsilon. The actual copy displacements are not changed. -/
theorem affine_retained_weights_static_atEpsilon {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (weights : LocalWeights shape) {a B : ℕ} (pairs : Fin a → Fin B × Fin B) :
    retainedPopulationWeightsAtEpsilon grid (affinePairCopies pairs) weights =
      retainedPopulationWeightsAtEpsilon grid (affineStaticCopies a) weights := by
  funext j digit
  simp only [retainedPopulationWeightsAtEpsilon, affinePairCopies_parity, affineStaticCopies]

/-- Paper: b:sp-lowform. Every discarded affine weight is
likewise fixed before the original pair variables are integrated. -/
theorem affine_discarded_weights_static_atEpsilon {shape : LocalShape}
    {fixed : LocalFixed shape} {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (weights : LocalWeights shape) {a B : ℕ} (pairs : Fin a → Fin B × Fin B) :
    discardedPopulationWeightsAtEpsilon grid (affinePairCopies pairs) weights =
      discardedPopulationWeightsAtEpsilon grid (affineStaticCopies a) weights := by
  funext j digit
  simp only [discardedPopulationWeightsAtEpsilon, affinePairCopies_parity, affineStaticCopies]

/-- Paper: b:sp-iteration. The true original affine
terminal norm at the supplied epsilon belongs to the unit interval on
the full original state space, before any good-event restriction. -/
theorem affinePairTerminalAtEpsilon_bounds {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) {a : ℕ}
    (pairs : Fin a → AffineOriginalDrawSample fixed epsilon N ×
      AffineOriginalDrawSample fixed epsilon N) (x : ℤ) :
    0 ≤ affinePairTerminalAtEpsilon fixed grid weights datum pairs x ∧
      affinePairTerminalAtEpsilon fixed grid weights datum pairs x ≤ 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  apply norm_intervalMean_le
  intro t
  apply le_of_eq
  apply norm_upperCopyProduct
  intro z
  simp only [norm_prod, originalWindowFunction, norm_digitWindow, Finset.prod_const_one]

end GelfondSarnak.Local
