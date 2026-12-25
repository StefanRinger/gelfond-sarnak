module

public import GelfondSarnak.Local.PopulationLowerWindows

@[expose] public section

/-! # The finite original lower population is exactly the constructed lower product -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets
open scoped BigOperators

/-- The arithmetic representation of each actual copied displacement by the original selected leaf
steps. -/
def OriginalCopyLeafOffsets {κ : Type*} [Fintype κ] {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (v : OriginalTreeSample fixed N) (copies : κ → UpperCopy) (shifts : κ → ℕ → ℤ) : Prop :=
  ∀ copy, (copies copy).offset = ∑ i : Fin (parameterTree fixed).created.length,
    (actualTreeSteps fixed hs grid datum (originalSampleInput fixed N v)
      (parameterTree fixed).created.length (i.val + 1) : ℤ) * shifts copy (i.val + 1)

/-- Paper: b:sp-iteration, b:sp-lowform. The true lower-window start is the original substituted
argument plus its literal copied displacement. -/
theorem originalCopyLeafOffsets_start {κ : Type*} [Fintype κ] {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (v : OriginalTreeSample fixed N) (copies : κ → UpperCopy) (shifts : κ → ℕ → ℤ)
    (hcopies : OriginalCopyLeafOffsets fixed hs grid datum v copies shifts) (copy : κ) :
    shiftedTreePoint fixed hs grid datum (originalSampleInput fixed N v) (shifts copy) =
      actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v) + (copies copy).offset := by
  unfold shiftedTreePoint
  rw [hcopies copy]

/-- Paper: b:sp-iteration, b:sp-lowform. A single copied original signed factor is exactly its
actual lower window with both original signs absorbed in the digit weight. -/
theorem conjugate_original_window_eq_actual {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (v : OriginalTreeSample fixed N) (window : CubeLowerWindow grid)
    (weights : LocalWeights shape) (copy : UpperCopy) (X t : ℤ)
    (hstart : window.start hs datum v = X + copy.offset) :
    conjugatePow copy.parity (originalWindowFunction fixed (localEpsilon fixed) N weights datum
      ⟨window.label, window.height⟩ (X + (datum.step : ℤ) * t + copy.offset)) =
        window.actualWindow hs datum v
          (signedDigitWeight (copy.parity + window.label.1.val) (weights window.label.2.1 window.label.2.2)) t := by
  rw [conjugatePow_originalWindowFunction]
  have harg : ((X + (datum.step : ℤ) * t + copy.offset : ℤ) : ℝ) =
      (window.start hs datum v : ℝ) + (datum.step : ℝ) * (t : ℝ) := by
    rw [hstart]
    push_cast
    ring
  rw [harg]
  simp only [CubeLowerWindow.actualWindow, CubeLowerWindow.modulus, Nat.cast_pow]

/-- Paper: b:sp-iteration, b:sp-lowform. The entire original copied lower product equals the
constructed lower product over the exact retained/discarded Fin-enumerations, with all original
conjugations and original shifts retained. -/
theorem original_population_lower_product {κ : Type*} [Fintype κ] {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree) {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N) (datum : LocalDatum shape)
    (v : OriginalTreeSample fixed N) (copies : κ → UpperCopy) (shifts : κ → ℕ → ℤ)
    (hadmissible : ∀ copy, AdmissibleLeafShift fixed N (shifts copy))
    (hcopies : OriginalCopyLeafOffsets fixed hs grid datum v copies shifts)
    (weights : LocalWeights shape) (t : ℤ) :
    upperCopyProduct copies (fun z => ∏ j ∈ originalLowerWindows grid,
      originalWindowFunction fixed (localEpsilon fixed) N weights datum j z)
      (actualTreeTranslation fixed hs grid datum (originalSampleInput fixed N v) + (datum.step : ℤ) * t) =
        cubeLowerProduct hs datum v (retainedPopulationWindows grid shifts hadmissible)
          (discardedPopulationWindows grid shifts hadmissible)
          (retainedPopulationWeights grid copies weights) (discardedPopulationWeights grid copies weights) t := by
  rw [original_lower_population_factorization]
  unfold cubeLowerProduct
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro p _
    exact conjugate_original_window_eq_actual hs grid datum v
      (retainedPopulationWindows grid shifts hadmissible p) weights
      (copies (retainedPopulationEnum κ grid p).1) _ t
      (originalCopyLeafOffsets_start fixed hs grid datum v copies shifts hcopies _)
  · apply Finset.prod_congr rfl
    intro p _
    exact conjugate_original_window_eq_actual hs grid datum v
      (discardedPopulationWindows grid shifts hadmissible p) weights
      (copies (discardedPopulationEnum κ grid p).1) _ t
      (originalCopyLeafOffsets_start fixed hs grid datum v copies shifts hcopies _)

end GelfondSarnak.Local
