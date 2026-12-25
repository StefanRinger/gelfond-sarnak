import GelfondSarnak.Local.OriginalUpperCellJoint
import GelfondSarnak.Local.OriginalUpperClosing

/-! # The actual original cell target after the unchanged final upper root

This is the concrete original-measure upper closing step for cell values.
The retained decay exponent is independent of digit defects. The actual
terminal lower population remains the input of the separate lower step.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- Paper: b:sp-iteration and b:thm-window-transfer. The literal original cell target follows
from the separate terminal lower-cell integral estimate. The upper law,
original data mass, data-only amplitude, full moment, and substitution
error are unchanged. Only the actual upper factors being removed are unit. -/
theorem eventually_original_cell_local_from_terminal {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
      (∀ j ∈ originalUpperWindows grid,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1) →
      ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (amplitude : Fin count → ℂ), (∀ i, ‖amplitude i‖ ≤ 1) →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (_ : MeasurableSpace (OriginalUpperHistory fixed N))
        (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N)),
      ∀ c K B : ℝ, 0 < c → 0 ≤ K → 0 ≤ B →
      ((∫ point, originalUpperCellTerminalValue fixed hs grid weights table data hQ
          point.1 point.2.1 point.2.2
          ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) ≤
        K * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-c) +
          B / localRadix fixed (localEpsilon fixed) N) →
      originalCellContractionQuantity fixed (localEpsilon fixed) N table data amplitude ≤
        originalUpperClosingConstant fixed K B *
          (localRadix fixed (localEpsilon fixed) N : ℝ) ^
            (-finalMomentGain c (originalUpperMomentExponent fixed)) := by
  filter_upwards [eventually_original_upper_cell_moment fixed hs,
    eventually_original_cell_target_initial_integral fixed hs] with N hmoment hvalue
  intro grid weights table hbound hunit count data hh amplitude hamp hpos hQ _ _
    c K B hc hK hB hterminal
  let μ := originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)
  let f (point : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)) :=
    originalUpperCellInitialValue fixed hs grid weights table data hQ point.1 point.2.1
  have hf (point : OriginalExtendedState fixed N count (OriginalUpperHistory fixed N)) :
      0 ≤ f point ∧ f point ≤ 1 :=
    originalUpperCellInitialValue_bounds fixed hs grid weights table hbound data hQ point.1 point.2.1
  have hm := hmoment grid weights table hbound hunit count data hh hpos hQ inferInstance inferInstance
  have hm' : (∫ point, f point ^ originalUpperMomentExponent fixed ∂μ) ≤
      K * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-c * (1 : ℝ)) +
        (B + fixed.massBound * originalUpperTotalError fixed) /
          localRadix fixed (localEpsilon fixed) N := by
    simp only [mul_one]
    apply hm.trans
    apply (add_le_add hterminal le_rfl).trans_eq
    ring
  have hv := hvalue grid weights table hbound count data hh amplitude hamp hpos hQ
    (OriginalUpperHistory fixed N) (originalUpperJointKernel fixed hs grid weights data hQ)
  have hv' : originalCellContractionQuantity fixed (localEpsilon fixed) N table data amplitude ≤
      (∫ point, f point ∂μ) +
        fixed.massBound * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-4 : ℝ) := by
    rw [Real.rpow_neg_ofNat, zpow_neg]
    exact hv
  have hmass : μ.real univ ≤ fixed.massBound := by
    rw [originalExtendedMeasure_mass]
    exact hh.1
  have h := final_original_contraction μ f (measurable_of_countable f)
    (fun point => (hf point).1) (fun point => (hf point).2)
    (by exact_mod_cast (show 1 ≤ localRadix fixed (localEpsilon fixed) N by omega))
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) hc hK
    (add_nonneg hB (mul_nonneg fixed.massBound_pos.le (originalUpperTotalError_nonneg fixed)))
    fixed.massBound_pos.le hmass (originalUpperMomentExponent_pos fixed) hm' hv'
  simpa only [mul_one, originalUpperClosingConstant] using h

end GelfondSarnak.Local
