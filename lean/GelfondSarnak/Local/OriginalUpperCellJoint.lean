import GelfondSarnak.Local.OriginalCellInitialMeasure
import GelfondSarnak.Local.OriginalUpperJoint

/-! # The actual original upper cell moment under the same joint measure

The old originalUpperJointKernel and OriginalUpperHistory are used
literally. Only the initial and terminal observable values are cells.
There is no conditioning, mass renormalization, or replacement of laws.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Probability Filter

/-- The actual terminal lower-cell norm at one original sample and history. -/
def originalUpperCellTerminalValue {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ)
    {count : ℕ} (data : LocalData shape count)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (i : Fin count) (v : OriginalTreeSample fixed N)
    (history : OriginalUpperHistory fixed N) : ℝ :=
  (originalUpperModel fixed hs grid weights (data.datum i) (originalSampleInput fixed N v) hQ).cellValue
    table (leafCount fixed) history

/-- Paper: b:sp-iteration and b:thm-window-transfer. Terminal cell values are bounded on every
original history, including data of zero original mass. -/
theorem originalUpperCellTerminalValue_bounds {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ)
    (hbound : ∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
      ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1)
    {count : ℕ} (data : LocalData shape count)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (i : Fin count) (v : OriginalTreeSample fixed N)
    (history : OriginalUpperHistory fixed N) :
    0 ≤ originalUpperCellTerminalValue fixed hs grid weights table data hQ i v history ∧
      originalUpperCellTerminalValue fixed hs grid weights table data hQ i v history ≤ 1 :=
  UpperIterationModel.cellValue_bounds _ table
    (fun j _ => localBaseRadix_pos_for_cells fixed (localEpsilon fixed) N j.1.2.1)
    hbound _ _

/-- Paper: b:sp-iteration and b:thm-window-transfer. The genuine upper cell moment integrates
under the unchanged original extended measure. The only table conditions
are actual finite-cell bounds and unit upper factors being removed. All
root and affine geometry is discharged by the original tests. -/
theorem eventually_original_upper_cell_moment {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (table : OriginalWindowIndex shape → ℕ → ℂ),
      (∀ j ∈ originalFullWindows fixed (localEpsilon fixed) N,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ ≤ 1) →
      (∀ j ∈ originalUpperWindows grid,
        ∀ v, v < localBaseRadix fixed (localEpsilon fixed) N j.1.2.1 → ‖table j v‖ = 1) →
      ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ (hpos : ∀ k, 0 < originalInputLength fixed N k)
        (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
        (_ : MeasurableSpace (OriginalUpperHistory fixed N))
        (_ : MeasurableSingletonClass (OriginalUpperHistory fixed N)),
      (∫ p, originalUpperCellInitialValue fixed hs grid weights table data hQ p.1 p.2.1 ^
        originalUpperMomentExponent fixed
        ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) ≤
      (∫ p, originalUpperCellTerminalValue fixed hs grid weights table data hQ p.1 p.2.1 p.2.2
        ∂originalExtendedMeasure data hpos (originalUpperJointKernel fixed hs grid weights data hQ)) +
          fixed.massBound * originalUpperTotalError fixed / localRadix fixed (localEpsilon fixed) N := by
  filter_upwards [eventually_original_upper_cell_iteration fixed hs] with N hiter
  intro grid weights table hbound hunit count data hh hpos hQ _ _
  apply original_extended_moment_integration data hpos
    (originalUpperJointKernel fixed hs grid weights data hQ)
    (originalUpperCellInitialValue fixed hs grid weights table data hQ)
    (originalUpperCellTerminalValue fixed hs grid weights table data hQ)
    (originalUpperMomentExponent fixed)
    (by exact_mod_cast (show 0 < localRadix fixed (localEpsilon fixed) N by omega))
    (originalUpperTotalError_nonneg fixed) hh.1
  intro i hi v
  exact hiter grid weights table hbound hunit (data.datum i) (hh.2.1 i hi).2 v hQ

end GelfondSarnak.Local
