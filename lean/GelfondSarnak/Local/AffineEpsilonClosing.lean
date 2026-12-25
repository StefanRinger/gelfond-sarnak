import GelfondSarnak.Local.AffineEpsilonMoment

/-! # Final original affine contraction at the supplied epsilon

The new fixed moment order and its actual original measure are retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- The fixed constant after the one original affine stage and its final moment root. -/
def affineClosingConstantAtEpsilon {shape : LocalShape} (fixed : LocalFixed shape) (epsilon K B : ℝ) : ℝ :=
  max fixed.massBound (K + (B + fixed.massBound *
    affineUpperErrorAtEpsilon fixed epsilon (affineDirectionsAtEpsilon fixed epsilon)))

/-- Paper: final roots in b:local-window. The original affine
closing constant is positive independently of all digit weights and data. -/
theorem affineClosingConstantAtEpsilon_pos {shape : LocalShape} (fixed : LocalFixed shape) (epsilon K B : ℝ) :
    0 < affineClosingConstantAtEpsilon fixed epsilon K B :=
  fixed.massBound_pos.trans_le (le_max_left _ _)

/-- Paper: b:sp-iteration and final roots in b:local-window. The
literal original affine local target follows from its lower terminal
integral under the same actual selected pair kernel. The upper estimate,
original measure, amplitude and uniform final exponent are all proved. -/
theorem eventually_affine_local_from_terminal_atEpsilon {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hsmaller : epsilon ≤ localEpsilon fixed) :
    ∀ᶠ N : ℝ in atTop, ∀ (hN : 1 ≤ N)
      (grid : LocalGrid fixed epsilon N) (weights : LocalWeights shape)
      (count : ℕ) (data : LocalData shape count) (hh : LocalHypotheses grid data)
      (amplitude : Fin count → ℂ) (hamp : ∀ i, ‖amplitude i‖ ≤ 1)
      (hQ : 4 ≤ localRadix fixed epsilon N)
      (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
    let a := affineDirectionsAtEpsilon fixed epsilon
    let kernel := affineOriginalPairKernel grid data hs (fun i hi => (hh.2.1 i hi).2) hQ a
      (originalUpperFallback grid) hfallback
    ∀ c K B : ℝ, 0 < c → 0 ≤ K → 0 ≤ B →
    ((∫ p, affinePairTerminalAtEpsilon fixed grid weights (data.datum p.1) p.2.2 (p.2.1.val : ℤ)
      ∂affineExtendedMeasure data kernel) ≤
      K * (localRadix fixed epsilon N : ℝ) ^
        (-c * carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) +
          B / localRadix fixed epsilon N) →
    localContractionQuantity fixed epsilon N weights data amplitude ≤
      affineClosingConstantAtEpsilon fixed epsilon K B * (localRadix fixed epsilon N : ℝ) ^
        (-finalMomentGain c (2 ^ a) *
          carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) := by
  filter_upwards [eventually_affine_moment_atEpsilon fixed hs hepsilon hsmaller] with N hmoment
  intro hN grid weights count data hh amplitude hamp hQ hfallback
  dsimp only
  intro c K B hc hK hB hterminal
  let a := affineDirectionsAtEpsilon fixed epsilon
  let kernel := affineOriginalPairKernel grid data hs (fun i hi => (hh.2.1 i hi).2) hQ a
    (originalUpperFallback grid) hfallback
  let μ := affineExtendedMeasure data kernel
  let f (p : AffineExtendedState N count (AffinePairsAtEpsilon fixed epsilon N)) :=
    ‖localInnerMean fixed epsilon N weights (data.datum p.1)‖
  have hZ : 0 < localOuterLength N := affinePoolLengthAtEpsilon_pos fixed epsilon hN 1
  have hm := hmoment hN grid weights count data (fun i hi => (hh.2.1 i hi).2) hh.1 hQ hfallback
  have hm' : (∫ p, f p ^ (2 ^ a) ∂μ) ≤
      K * (localRadix fixed epsilon N : ℝ) ^
        (-c * carryDefect (shape.base fixed.reference.2.1) (weights fixed.reference.2.1 fixed.reference.2.2)) +
        (B + fixed.massBound * affineUpperErrorAtEpsilon fixed epsilon a) / localRadix fixed epsilon N := by
    apply hm.trans
    apply (add_le_add hterminal le_rfl).trans_eq
    ring
  have hmass : μ.real univ ≤ fixed.massBound := by
    rw [affineExtendedMeasure_mass data kernel hZ]
    exact hh.1
  have hv := affine_target_initial_integral_atEpsilon fixed epsilon weights data kernel hZ amplitude hamp
  apply hv.trans
  exact final_original_moment_contraction μ f (measurable_of_countable f) (fun _ => norm_nonneg _)
    (fun p => localInnerMean_norm_le fixed epsilon N weights (data.datum p.1))
    (by exact_mod_cast (show 1 ≤ localRadix fixed epsilon N by omega))
    (carryDefect_nonneg _ _) (carryDefect_le_two _ _) hK
    (add_nonneg hB (mul_nonneg fixed.massBound_pos.le (affineUpperErrorAtEpsilon_nonneg fixed epsilon a)))
    hmass (pow_pos (by decide : 0 < 2) a) hm'

end GelfondSarnak.Local
