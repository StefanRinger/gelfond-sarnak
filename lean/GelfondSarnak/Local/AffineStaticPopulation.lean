module

public import GelfondSarnak.Local.AffinePopulationMarginals

@[expose] public section

/-! # The affine lower weights depend only on original masks, never on drawn values -/

set_option autoImplicit false
noncomputable section
open Classical
namespace GelfondSarnak.Local
open Parameters Targets

/-- The static mask signs used for the entire original affine measure. -/
def affineStaticCopies (a : ℕ) (copy : PUnit.{1} × Finset (Fin a)) : UpperCopy :=
  ⟨0, copy.2.card⟩

/-- Paper: b:sp-lowform. Every retained affine weight is the same fixed signed original digit weight
across the entire original measure. -/
theorem affine_retained_weights_static {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape) {a B : ℕ}
    (pairs : Fin a → Fin B × Fin B) :
    retainedPopulationWeights grid (affinePairCopies pairs) weights =
      retainedPopulationWeights grid (affineStaticCopies a) weights := by
  funext j digit
  simp only [retainedPopulationWeights, affinePairCopies_parity, affineStaticCopies]

/-- Paper: b:sp-lowform. Every discarded affine weight is likewise fixed before the original drawing
variables are integrated. -/
theorem affine_discarded_weights_static {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape) {a B : ℕ}
    (pairs : Fin a → Fin B × Fin B) :
    discardedPopulationWeights grid (affinePairCopies pairs) weights =
      discardedPopulationWeights grid (affineStaticCopies a) weights := by
  funext j digit
  simp only [discardedPopulationWeights, affinePairCopies_parity, affineStaticCopies]

/-- Paper: b:sp-iteration. The true affine terminal norm is always in the original unit interval,
before restricting to any good event. -/
theorem affineOriginalPairTerminal_bounds {shape : LocalShape} (fixed : LocalFixed shape)
    {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) {a : ℕ}
    (pairs : Fin a → AffineOriginalDrawSample fixed (localEpsilon fixed) N ×
      AffineOriginalDrawSample fixed (localEpsilon fixed) N) (x : ℤ) :
    0 ≤ affineOriginalPairTerminal fixed grid weights datum pairs x ∧
      affineOriginalPairTerminal fixed grid weights datum pairs x ≤ 1 := by
  refine ⟨norm_nonneg _, ?_⟩
  apply norm_intervalMean_le
  intro t
  apply le_of_eq
  apply norm_upperCopyProduct
  intro z
  simp only [norm_prod, originalWindowFunction, norm_digitWindow, Finset.prod_const_one]

end GelfondSarnak.Local
