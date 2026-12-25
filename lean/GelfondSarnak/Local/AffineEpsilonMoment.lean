import GelfondSarnak.Local.AffineEpsilonInitialMeasure
import GelfondSarnak.Local.AffineEpsilonUpperThreshold
import GelfondSarnak.Local.AffineExtendedMarginals
import GelfondSarnak.Local.FinalMomentBudget

/-! # The original affine upper moment at the supplied epsilon

The actual recomputed directions and original selected pair law are used. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- The literal independent pairs in the one original affine stage. -/
abbrev AffinePairsAtEpsilon {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ) :=
  Fin (affineDirectionsAtEpsilon fixed epsilon) →
    AffineOriginalDrawSample fixed epsilon N × AffineOriginalDrawSample fixed epsilon N

/-- Paper: b:sp-iteration. The complete original affine upper
moment estimate integrates under exactly the original mass and selected
pair kernel. All constants precede the weights, data and growing scale. -/
theorem eventually_affine_moment_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hsmaller : epsilon ≤ localEpsilon fixed) :
    ∀ᶠ N : ℝ in atTop, ∀ (hN : 1 ≤ N)
      (grid : LocalGrid fixed epsilon N) (weights : LocalWeights shape)
      (count : ℕ) (data : LocalData shape count)
      (hroot : ∀ i, 0 < data.mass i → LocalRootTests grid (data.datum i))
      (hmass : (∑ i, data.mass i) ≤ fixed.massBound)
      (hQ : 4 ≤ localRadix fixed epsilon N)
      (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
    let a := affineDirectionsAtEpsilon fixed epsilon
    let kernel := affineOriginalPairKernel grid data hs hroot hQ a (originalUpperFallback grid) hfallback
    (∫ p, ‖localInnerMean fixed epsilon N weights (data.datum p.1)‖ ^ (2 ^ a)
      ∂affineExtendedMeasure data kernel) ≤
      (∫ p, affinePairTerminalAtEpsilon fixed grid weights (data.datum p.1) p.2.2 (p.2.1.val : ℤ)
        ∂affineExtendedMeasure data kernel) +
      fixed.massBound * affineUpperErrorAtEpsilon fixed epsilon a / localRadix fixed epsilon N := by
  filter_upwards [eventually_affine_upper_atEpsilon fixed hs hepsilon hsmaller] with N hupper
  intro hN grid weights count data hroot hmass hQ hfallback
  dsimp only
  let a := affineDirectionsAtEpsilon fixed epsilon
  let kernel := affineOriginalPairKernel grid data hs hroot hQ a (originalUpperFallback grid) hfallback
  have hZ : 0 < localOuterLength N := affinePoolLengthAtEpsilon_pos fixed epsilon hN 1
  apply affine_extended_moment_integration data kernel hZ
    (fun i => ‖localInnerMean fixed epsilon N weights (data.datum i)‖)
    (fun i x pairs => affinePairTerminalAtEpsilon fixed grid weights (data.datum i) pairs (x.val : ℤ))
    (2 ^ a) (by exact_mod_cast (show 0 < localRadix fixed epsilon N by omega))
    (affineUpperErrorAtEpsilon_nonneg fixed epsilon a) hmass
  intro i hi
  have h := hupper hN grid weights (data.datum i) (hroot i hi) hQ hfallback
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
