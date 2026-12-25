module

public import GelfondSarnak.Local.AffineOriginalMoment

@[expose] public section

/-! # Final original affine contraction after the actual lower integral estimate -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- The fixed constant after the one original affine stage and its final moment root. -/
def affineOriginalClosingConstant {shape : LocalShape} (fixed : LocalFixed shape) (K B : ℝ) : ℝ :=
  max fixed.massBound (K + (B + fixed.massBound *
    affineOriginalUpperError fixed (originalUpperDirections fixed 0)))

/-- Paper: final roots in b:local-window. The original affine
closing constant is positive independently of all digit weights and data. -/
theorem affineOriginalClosingConstant_pos {shape : LocalShape} (fixed : LocalFixed shape) (K B : ℝ) :
    0 < affineOriginalClosingConstant fixed K B :=
  fixed.massBound_pos.trans_le (le_max_left _ _)

/-- Paper: b:sp-iteration and final roots in b:local-window. The
literal original affine local target follows from its lower terminal
integral under the same actual selected pair kernel. The upper estimate,
original measure, amplitude and uniform final exponent are all proved. -/
theorem eventually_affine_local_from_terminal {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) :
    ∀ᶠ N : ℝ in atTop, ∀ (hN : 1 ≤ N)
      (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape)
      (count : ℕ) (data : LocalData shape count) (hh : LocalHypotheses grid data)
      (amplitude : Fin count → ℂ) (hamp : ∀ i, ‖amplitude i‖ ≤ 1)
      (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
      (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
    let a := originalUpperDirections fixed 0
    let kernel := affineOriginalPairKernel grid data hs (fun i hi => (hh.2.1 i hi).2) hQ a
      (originalUpperFallback grid) hfallback
    ∀ c K B : ℝ, 0 < c → 0 ≤ K → 0 ≤ B →
    ((∫ p, affineOriginalPairTerminal fixed grid weights (data.datum p.1) p.2.2 (p.2.1.val : ℤ)
      ∂affineExtendedMeasure data kernel) ≤
      K * (localRadix fixed (localEpsilon fixed) N : ℝ) ^
        (-c * carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) +
          B / localRadix fixed (localEpsilon fixed) N) →
    localContractionQuantity fixed (localEpsilon fixed) N weights data amplitude ≤
      affineOriginalClosingConstant fixed K B * (localRadix fixed (localEpsilon fixed) N : ℝ) ^
        (-finalMomentGain c (2 ^ a) *
          carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  filter_upwards [eventually_affine_original_moment fixed hs] with N hmoment
  intro hN grid weights count data hh amplitude hamp hQ hfallback
  dsimp only
  intro c K B hc hK hB hterminal
  let a := originalUpperDirections fixed 0
  let kernel := affineOriginalPairKernel grid data hs (fun i hi => (hh.2.1 i hi).2) hQ a
    (originalUpperFallback grid) hfallback
  let μ := affineExtendedMeasure data kernel
  let f (p : AffineExtendedState N count (AffineOriginalPairs fixed N)) :=
    ‖localInnerMean fixed (localEpsilon fixed) N weights (data.datum p.1)‖
  have hZ : 0 < localOuterLength N := affineOriginalPoolLength_pos fixed hN 1
  have hm := hmoment hN grid weights count data (fun i hi => (hh.2.1 i hi).2) hh.1 hQ hfallback
  have hm' : (∫ p, f p ^ (2 ^ a) ∂μ) ≤
      K * (localRadix fixed (localEpsilon fixed) N : ℝ) ^
        (-c * carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) +
        (B + fixed.massBound * affineOriginalUpperError fixed a) / localRadix fixed (localEpsilon fixed) N := by
    apply hm.trans
    apply (add_le_add hterminal le_rfl).trans_eq
    ring
  have hmass : μ.real univ ≤ fixed.massBound := by
    rw [affineExtendedMeasure_mass data kernel hZ]
    exact hh.1
  have hv := affine_target_initial_integral fixed weights data kernel hZ amplitude hamp
  apply hv.trans
  exact final_original_moment_contraction μ f (measurable_of_countable f) (fun _ => norm_nonneg _)
    (fun p => localInnerMean_norm_le fixed (localEpsilon fixed) N weights (data.datum p.1))
    (by exact_mod_cast (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega))
    (carryDefect_nonneg _ _) (carryDefect_le_two _ _) hK
    (add_nonneg hB (mul_nonneg fixed.massBound_pos.le (affineOriginalUpperError_nonneg fixed a)))
    hmass (pow_pos (by decide : 0 < 2) a) hm'

end GelfondSarnak.Local
