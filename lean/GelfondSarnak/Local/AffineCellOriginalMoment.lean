import GelfondSarnak.Local.AffineInitialMeasure
import GelfondSarnak.Local.AffineCellOriginalUpperThreshold
import GelfondSarnak.Local.AffineOriginalMoment
import GelfondSarnak.Local.AffineExtendedMarginals
import GelfondSarnak.Local.FinalMomentBudget

/-! # The complete original affine upper moment under the actual data measure -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: b:sp-iteration and b:thm-window-transfer. The complete original affine upper
moment estimate integrates under exactly the original mass and selected
pair kernel. All constants precede the table, data and growing scale. -/
theorem eventually_affine_original_cell_moment {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) :
    ∀ᶠ N : ℝ in atTop, ∀ (hN : 1 ≤ N)
      (grid : LocalGrid fixed (localEpsilon fixed) N) (table : OriginalWindowIndex shape → ℕ → ℂ)
      (hbound : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1)
      (hunit : ∀ j ∈ originalUpperWindows grid,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1)
      (count : ℕ) (data : LocalData shape count)
      (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
      (hmass : (∑ i, data.mass i) ≤ fixed.massBound)
      (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
      (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
    let a := originalUpperDirections fixed 0
    let kernel := affineOriginalPairKernel grid data hs hroot hQ a (originalUpperFallback grid) hfallback
    (∫ p, ‖originalCellInnerMean fixed (localEpsilon fixed) N table (data.datum p.1)‖ ^ (2 ^ a)
      ∂affineExtendedMeasure data kernel) ≤
      (∫ p, affineOriginalCellPairTerminal fixed grid table (data.datum p.1) p.2.2 (p.2.1.val : ℤ)
        ∂affineExtendedMeasure data kernel) +
      fixed.massBound * affineOriginalUpperError fixed a / localRadix fixed (localEpsilon fixed) N := by
  filter_upwards [eventually_affine_original_upper_cell fixed hs] with N hupper
  intro hN grid table hbound hunit count data hroot hmass hQ hfallback
  dsimp only
  let a := originalUpperDirections fixed 0
  let kernel := affineOriginalPairKernel grid data hs hroot hQ a (originalUpperFallback grid) hfallback
  have hZ : 0 < localOuterLength N := affineOriginalPoolLength_pos fixed hN 1
  apply affine_extended_moment_integration data kernel hZ
    (fun i => ‖originalCellInnerMean fixed (localEpsilon fixed) N table (data.datum i)‖)
    (fun i x pairs => affineOriginalCellPairTerminal fixed grid table (data.datum i) pairs (x.val : ℤ))
    (2 ^ a) (by exact_mod_cast (show 0 < localRadix fixed (localEpsilon fixed) N by omega))
    (affineOriginalUpperError_nonneg fixed a) hmass
  intro i hi
  have h := hupper hN grid table hbound hunit (data.datum i) (hroot i hi) hQ hfallback
  dsimp only at h
  letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,hZ⟩⟩
  rw [FiniteLaw.real_commute] at h
  rw [FiniteLaw.uniform_real] at h
  simp only [Fintype.card_fin] at h
  convert h using 1
  congr 2
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [kernel, affineOriginalPairKernel]
  rw [affineOriginalDataFamily_positive grid data hs hroot hQ a (originalUpperFallback grid) hfallback i hi]

end GelfondSarnak.Local
