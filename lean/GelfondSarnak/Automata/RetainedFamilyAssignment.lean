import GelfondSarnak.Automata.OriginalRetainedWindows
import GelfondSarnak.Automata.BoundaryCellHistories

/-!
# Retained tests for the actual fixed finite cell family

The finite assignment is used at the original labels and heights. Its
retained entries need only their actual finite boundary histories and a
centered reference. The copied conjugations, original radix and finite
data measure are then handled by the proved automaton window estimate.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open Targets Local Parameters

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- Exactly the cell assignment used in the unchanged substitution interface. -/
def comparisonAssignedCells (hq : 2 ≤ q) {shape : LocalShape}
    (fixed : LocalFixed shape) (N : ℝ)
    (assignment : LocalLabel shape → ℕ → Fin (Fintype.card (ComparisonCellIndex S))) :
    LocalLabel shape → ℕ → ℕ → ℂ :=
  fun label height => comparisonCellFamily frames hq
    (localBaseRadix fixed (localEpsilon fixed) N label.2.1) (assignment label height)

/-- Paper: b:aut-comparison, window:substitution. Each original
assigned table is unit bounded at every value, uniformly in all scales. -/
theorem norm_comparisonAssignedCells_le_one (hq : 2 ≤ q) {shape : LocalShape}
    (fixed : LocalFixed shape) (N : ℝ)
    (assignment : LocalLabel shape → ℕ → Fin (Fintype.card (ComparisonCellIndex S)))
    (label : LocalLabel shape) (height value : ℕ) :
    ‖comparisonAssignedCells frames hq fixed N assignment label height value‖ ≤ 1 := by
  exact norm_comparisonCellTable_le_one frames hq _ _ _

/-- Paper: b:aut-comparison, window:substitution. Original
upper-copy conjugation gives precisely the parity of the same entry. -/
theorem conjugate_comparisonCellFamily_entry (hq : 2 ≤ q) (length : ℕ)
    (machine : Index) (incoming outgoing : Automaton.ImageState (S := S machine))
    (centered : Bool) (parity value : ℕ) :
    conjugatePow parity (comparisonCellFamily frames hq (q ^ length)
      (comparisonCellIndex machine incoming outgoing
        (if centered then .centered else .ordinary)) value) =
      (frames machine).windowEntryTable hq centered parity incoming outgoing length value := by
  cases centered
  · rw [if_neg Bool.false_ne_true, comparisonCellFamily_ordinary]
    rfl
  · rw [if_pos rfl, comparisonCellFamily_centered]
    rfl

/-- Paper: b:aut-comparison, b:thm-window-transfer. A fixed finite
family assignment with actual incoming image histories and a centered
reference satisfies the original retained-window test. All constants
precede the original scale, grid, assignment and finite boundary choices. -/
theorem exists_eventual_retained_test_of_cell_assignment
    (hq : 2 ≤ q) {shape : LocalShape} (fixed : LocalFixed shape)
    (hbase : ∀ a, shape.base a = q) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed (localEpsilon fixed) N,
        ∀ assignment : LocalLabel shape → ℕ → Fin (Fintype.card (ComparisonCellIndex S)),
          (∀ label ∈ fixed.retained,
            ∃ (machine : Index) (incoming outgoing : Automaton.ImageState (S := S machine))
              (centered : Bool),
              (M machine).HasImageHistory incoming ∧
              assignment label grid.retainedHeight = comparisonCellIndex machine incoming outgoing
                (if centered then .centered else .ordinary) ∧
              (label = fixed.reference → centered = true)) →
          WindowRetainedTest grid (comparisonAssignedCells frames hq fixed N assignment)
            saving constant := by
  obtain ⟨saving, constant, hsaving, hconstant, huniform⟩ :=
    exists_eventual_original_automata_retained_test frames hq fixed hbase
  refine ⟨saving, constant, hsaving, hconstant, ?_⟩
  filter_upwards [huniform] with N hN
  intro grid assignment hentry
  have hcopied : ∀ j : WindowRetainedIndex grid,
      ∃ (machine : Index) (incoming outgoing : Automaton.ImageState (S := S machine))
        (centered : Bool),
        (M machine).HasImageHistory incoming ∧
        assignment (retainedPopulationEnum (WindowTerminalCopy fixed) grid j).2.val.1
          (retainedPopulationEnum (WindowTerminalCopy fixed) grid j).2.val.2 =
            comparisonCellIndex machine incoming outgoing
              (if centered then .centered else .ordinary) ∧
        (j = windowRetainedReference grid → centered = true) := by
    intro j
    let pair := retainedPopulationEnum (WindowTerminalCopy fixed) grid j
    have hp := (Finset.mem_filter.1 pair.2.property).2
    obtain ⟨machine, incoming, outgoing, centered, hh, ha, hc⟩ := hentry pair.2.val.1 hp.1
    refine ⟨machine, incoming, outgoing, centered, hh, ?_, ?_⟩
    · change assignment pair.2.val.1 pair.2.val.2 = _
      rw [hp.2]
      exact ha
    · intro hj
      apply hc
      simp only [pair, hj, windowRetainedReference, retainedPopulationEnum_reference]
  choose machine incoming outgoing centered history hindex hcenter using hcopied
  let parity : WindowRetainedIndex grid → ℕ := fun j =>
    (upperPatternCopies (originalUpperDirections fixed) (originalUpperStageCount fixed)
      (retainedPopulationEnum (WindowTerminalCopy fixed) grid j).1).parity
  apply hN grid machine (comparisonAssignedCells frames hq fixed N assignment) centered
    (hcenter _ rfl) parity incoming outgoing history
  intro j value
  simp only [retainedCellTable, comparisonAssignedCells]
  rw [localBaseRadix_eq_automatic_radix fixed hq hbase,
    localRadix_automaticWindowLength fixed hbase, hindex j]
  exact conjugate_comparisonCellFamily_entry frames hq _ _ _ _ _ _ _

end
end GelfondSarnak.Automata
