import GelfondSarnak.Targets.WindowTransfer
import GelfondSarnak.Local.CellCubeNorm
import GelfondSarnak.Drawing.Lower.LocalTests

/-! # The literal retained window correlation as the actual cell Haar cube

This identifies the retained correlation of `Targets/WindowTransfer.lean` with the
bounded-cell lower kernel. No label, copy, height or sign is replaced.
-/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Local Parameters Targets

/-- The actual retained table, including every original static cube sign. -/
def windowRetainedCellTable {shape : LocalShape} {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    (index : WindowRetainedIndex grid) (v : ℕ) : ℂ :=
  let pair := retainedPopulationEnum (WindowTerminalCopy fixed) grid index
  conjugatePow
    (upperPatternCopies (originalUpperDirections fixed) (originalUpperStageCount fixed)
      pair.1).parity
    (cell pair.2.val.1 pair.2.val.2 v)

/-- Paper: b:lem-randomoffsets, b:thm-window-transfer. The retained product in the window
transfer is the Haar cell product of its copied tables. -/
theorem windowRetainedProduct_eq_haarCellProduct {shape : LocalShape}
    {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    (offset : WindowRetainedIndex grid → ℝ) (x : UnitAddCircle) :
    windowRetainedProduct grid cell offset x =
      Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle)
        (localRadix fixed (localEpsilon fixed) N)
        (windowRetainedCellTable grid cell) offset x := rfl

/-- Paper: b:lem-randomoffsets, b:thm-window-transfer. The
norm-averaged retained correlation is the bounded-function correlation, with the same lower cube
size and the same order of the two integrals. -/
theorem windowRetainedCorrelation_eq_functionWindowCorrelation {shape : LocalShape}
    {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    (offset : WindowRetainedIndex grid → ℝ) :
    windowRetainedCorrelation grid cell offset =
      Automata.functionWindowCorrelation (volume : Measure UnitAddCircle)
        (Automata.haarCellProduct (AddMonoidHom.id UnitAddCircle)
          (localRadix fixed (localEpsilon fixed) N)
          (windowRetainedCellTable grid cell) offset) (windowLowerCubeSize grid) := rfl

/-- Paper: b:thm-window-transfer. Bounds only on the original
actual cells bound every copied retained table, with all signs preserved. -/
theorem norm_windowRetainedCellTable_le_one {shape : LocalShape}
    {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ)
    (hcell : ∀ label height v,
      v < localBaseRadix fixed (localEpsilon fixed) N label.2.1 →
        ‖cell label height v‖ ≤ 1)
    (index : WindowRetainedIndex grid) (v : ℕ)
    (hv : v < localRadix fixed (localEpsilon fixed) N) :
    ‖windowRetainedCellTable grid cell index v‖ ≤ 1 := by
  let pair := retainedPopulationEnum (WindowTerminalCopy fixed) grid index
  have hretained : pair.2.val.1 ∈ fixed.retained :=
    (Finset.mem_filter.mp pair.2.property).2.1
  have hbase := (fixed.retained_group_base pair.2.val.1 hretained).2
  have hradix : localBaseRadix fixed (localEpsilon fixed) N pair.2.val.1.2.1 =
      localRadix fixed (localEpsilon fixed) N := by
    rw [hbase, Drawing.localBaseRadix_reference]
  change ‖conjugatePow _ (cell pair.2.val.1 pair.2.val.2 v)‖ ≤ 1
  rw [norm_conjugatePow]
  exact hcell pair.2.val.1 pair.2.val.2 v (by simpa only [hradix] using hv)

/-- The original zero copy contributes no conjugation. -/
private theorem upperCopyParity_zero (directions : ℕ → ℕ) (stage : ℕ) :
    upperCopyParity directions stage (zeroUpperCopyIndex directions stage) = 0 := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
    simp only [upperCopyParity, zeroUpperCopyIndex, Finset.card_empty, add_zero, ih]

/-- Paper: b:thm-window-transfer. The distinguished retained index reads the original
reference table at its selected height; it is neither reselected nor conjugated. -/
theorem windowRetainedCellTable_reference {shape : LocalShape}
    {fixed : LocalFixed shape} {N : ℝ}
    (grid : LocalGrid fixed (localEpsilon fixed) N)
    (cell : LocalLabel shape → ℕ → ℕ → ℂ) (v : ℕ) :
    windowRetainedCellTable grid cell (windowRetainedReference grid) v =
      cell fixed.reference grid.retainedHeight v := by
  simp only [windowRetainedCellTable, windowRetainedReference,
    retainedPopulationEnum_reference, upperPatternCopies, upperCopyParity_zero,
    conjugatePow]

end GelfondSarnak.Transfer
