import GelfondSarnak.Automata.BoundaryCellHistories

/-!
# The exact original-label expansion with one selected centered output

Arbitrary original labels may use original, structured or normalized
balanced terminal rows. Exactly one chosen label uses the centered
boundary expansion. All other labels use unchanged ordinary transitions,
including balanced outputs in the first Type-II group. Products are
expanded over the same finite family with no additional window label.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

variable {q : ℕ} {Index Label : Type*} [Fintype Index] [Fintype Label]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- The genuine finite boundary arrays for the selected and other labels. -/
abbrev ComparisonFamilyTerm (machine : Label → Index) (selected : Label)
    (lowerCount higherCount : ℕ) :=
  (M (machine selected)).ReachableSelectedBoundaryAssignments lowerCount higherCount ×
    ((label : {label : Label // label ≠ selected}) →
      (M (machine label.val)).ReachableBoundaryAssignments (lowerCount + (higherCount + 1)))

/-- The actual cell assignment on exactly the original labels and heights. -/
def comparisonFamilyAssignment (machine : Label → Index) (selected : Label)
    {lowerCount higherCount : ℕ}
    (term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount)
    (label : Label) (height : ℕ) : Fin (Fintype.card (ComparisonCellIndex S)) :=
  if h : label = selected then
    selectedOriginalCellAssignment (machine selected) (M (machine selected)).tracked.initial term.1.val height
  else ordinaryOriginalCellAssignment (machine label) (M (machine label)).tracked.initial
    (term.2 ⟨label, h⟩).val height

variable {A : Index → Type*} [∀ j, Fintype (A j)]

/-- The exact terminal coefficient, independent of every growing scale,
real input, height readout and inner averaging variable. -/
def comparisonFamilyCoefficient (hq : 2 ≤ q) (output : ∀ j, S j → A j)
    (test : ∀ j, A j → ℂ) (machine : Label → Index) (selected : Label)
    (kind : Label → ComparisonRowKind) {lowerCount higherCount : ℕ}
    (term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount) : ℂ :=
  (frames (machine selected)).selectedBoundaryCoefficient hq ⟨0, by omega⟩
      (output (machine selected)) (test (machine selected)) term.1.val *
    ∏ label : {label : Label // label ≠ selected},
      (frames (machine label.val)).ordinaryComparisonBoundaryCoefficient hq ⟨0, by omega⟩
        (output (machine label.val)) (test (machine label.val)) (kind label.val) (term.2 label)

/-- The actual original-label fixed-family product at one real input vector. -/
def comparisonFamilyCellProduct (hq : 2 ≤ q) (machine : Label → Index) (selected : Label)
    {lowerCount higherCount : ℕ}
    (term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount)
    (b : ℕ) (y : Label → ℝ) : ℂ :=
  ∏ label : Label, ∏ height ∈ Finset.Icc 1 (lowerCount + (higherCount + 1)),
    Targets.windowCellValue (q ^ b)
      (comparisonCellFamily frames hq (q ^ b)
        (comparisonFamilyAssignment machine selected term label height))
      (y label / (q ^ b : ℕ) ^ height)

/-- Paper: b:aut-comparison, window:substitution. Separating
the one selected label preserves literally all other original labels,
their original natural heights and their one-table assignments. -/
theorem comparisonFamilyCellProduct_selected (hq : 2 ≤ q)
    (machine : Label → Index) (selected : Label) {lowerCount higherCount : ℕ}
    (term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount)
    (b : ℕ) (y : Label → ℝ) :
    comparisonFamilyCellProduct frames hq machine selected term b y =
      (∏ height ∈ Finset.Icc 1 (lowerCount + (higherCount + 1)),
        Targets.windowCellValue (q ^ b)
          (comparisonCellFamily frames hq (q ^ b)
            (selectedOriginalCellAssignment (machine selected)
              (M (machine selected)).tracked.initial term.1.val height))
          (y selected / (q ^ b : ℕ) ^ height)) *
      ∏ label : {label : Label // label ≠ selected},
        ∏ height ∈ Finset.Icc 1 (lowerCount + (higherCount + 1)),
          Targets.windowCellValue (q ^ b)
            (comparisonCellFamily frames hq (q ^ b)
              (ordinaryOriginalCellAssignment (machine label.val)
                (M (machine label.val)).tracked.initial (term.2 label).val height))
            (y label.val / (q ^ b : ℕ) ^ height) := by
  rw [comparisonFamilyCellProduct, prod_eq_selected_mul_prod_ne selected]
  apply congrArg₂ (fun x y : ℂ => x * y)
  · apply Finset.prod_congr rfl
    intro height _
    simp [comparisonFamilyAssignment]
  · apply Finset.prod_congr rfl
    intro label _
    apply Finset.prod_congr rfl
    intro height _
    simp [comparisonFamilyAssignment, label.property]

/-- Paper: b:aut-comparison. Every actual combined terminal
coefficient is unit bounded before all scales and real input choices. -/
theorem norm_comparisonFamilyCoefficient_le_one (hq : 2 ≤ q)
    (output : ∀ j, S j → A j) (test : ∀ j, A j → ℂ)
    (htest : ∀ j a, ‖test j a‖ ≤ 1) (machine : Label → Index) (selected : Label)
    (kind : Label → ComparisonRowKind) {lowerCount higherCount : ℕ}
    (term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount) :
    ‖comparisonFamilyCoefficient frames hq output test machine selected kind term‖ ≤ 1 := by
  rw [comparisonFamilyCoefficient, norm_mul, norm_prod]
  have hselected := (frames (machine selected)).norm_selectedBoundaryCoefficient_le_one
    hq ⟨0, by omega⟩ (output (machine selected)) (test (machine selected))
    (htest (machine selected)) term.1.val
  have hothers : (∏ label : {label : Label // label ≠ selected},
      ‖(frames (machine label.val)).ordinaryComparisonBoundaryCoefficient hq ⟨0, by omega⟩
        (output (machine label.val)) (test (machine label.val)) (kind label.val) (term.2 label)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun label _ => (frames (machine label.val)).norm_ordinaryComparisonBoundaryCoefficient_le_one
        hq ⟨0, by omega⟩ (output (machine label.val)) (test (machine label.val))
        (htest (machine label.val)) (kind label.val) (term.2 label))
  simpa only [one_mul] using mul_le_mul hselected hothers
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one

/-- Paper: b:aut-comparison. The number of genuine boundary
terms has the original fixed product bound, with one tracked state per
existing label and window. Restricting to histories only reduces it. -/
theorem card_comparisonFamilyTerm_le (machine : Label → Index) (selected : Label)
    (lowerCount higherCount : ℕ) :
    Fintype.card (ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount) ≤
      ∏ label : Label, Fintype.card (Automaton.ImageState (S := S (machine label))) ^
        (lowerCount + (higherCount + 1)) := by
  have hprod : (∏ label : Label, Fintype.card (Automaton.ImageState (S := S (machine label))) ^
        (lowerCount + (higherCount + 1))) =
      Fintype.card (Automaton.ImageState (S := S (machine selected))) ^
        (lowerCount + (higherCount + 1)) *
      ∏ label : {label : Label // label ≠ selected},
        Fintype.card (Automaton.ImageState (S := S (machine label.val))) ^
          (lowerCount + (higherCount + 1)) := by
    rw [← Finset.prod_subtype (Finset.univ.erase selected) (fun label => by simp)
      (fun label => Fintype.card (Automaton.ImageState (S := S (machine label))) ^
        (lowerCount + (higherCount + 1)))]
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ selected)).symm
  rw [hprod]
  change Fintype.card (_ × _) ≤ _
  rw [Fintype.card_prod, Fintype.card_pi]
  apply Nat.mul_le_mul
  · simpa only [Nat.add_assoc, Nat.add_comm 1 higherCount] using
      (M (machine selected)).card_reachableSelectedBoundaryAssignments_le lowerCount higherCount
  · exact Finset.prod_le_prod' fun label _ =>
      (M (machine label.val)).card_reachableBoundaryAssignments_le _

/-- Paper: b:aut-comparison. The actual complete original-label
coefficient mass obeys the same fixed boundary budget. -/
theorem sum_norm_comparisonFamilyCoefficient_le (hq : 2 ≤ q)
    (output : ∀ j, S j → A j) (test : ∀ j, A j → ℂ)
    (htest : ∀ j a, ‖test j a‖ ≤ 1) (machine : Label → Index) (selected : Label)
    (kind : Label → ComparisonRowKind) (lowerCount higherCount : ℕ) :
    (∑ term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount,
      ‖comparisonFamilyCoefficient frames hq output test machine selected kind term‖) ≤
      ∏ label : Label, (Fintype.card (Automaton.ImageState (S := S (machine label))) : ℝ) ^
        (lowerCount + (higherCount + 1)) := by
  calc
    _ ≤ ∑ _term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount, (1 : ℝ) :=
      Finset.sum_le_sum fun term _ =>
        norm_comparisonFamilyCoefficient_le_one frames hq output test htest machine selected kind term
    _ = (Fintype.card (ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount) : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_comparisonFamilyTerm_le (M := M) machine selected lowerCount higherCount

/-- Paper: b:aut-comparison, window:substitution. The actual
product of natural outputs on all original labels has a fixed finite
cell-family expansion. Exactly the chosen balanced label is centered;
all remaining original, structured or balanced labels use ordinary
entries, including the balanced label in the first Type-II group. -/
theorem comparisonNaturalProduct_eq_familyExpansion (hq : 2 ≤ q)
    (output : ∀ j, S j → A j) (test : ∀ j, A j → ℂ)
    (hzero : ∀ j s, output j ((M j).step ⟨0, by omega⟩ s) = output j s)
    (machine : Label → Index) (selected : Label) (kind : Label → ComparisonRowKind)
    (hkind : kind selected = .balanced) (b lowerCount higherCount : ℕ)
    (y : Label → ℝ) (hy : ∀ label, 0 ≤ ⌊y label⌋)
    (hrange : ∀ label, ⌊y label⌋.toNat < q ^ (b * (lowerCount + (higherCount + 1)))) :
    (∏ label : Label, (M (machine label)).tracked.lsdOutput hq
      ((frames (machine label)).comparisonOutputRow hq ⟨0, by omega⟩
        (output (machine label)) (test (machine label)) (kind label)) ⌊y label⌋.toNat) =
      ∑ term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount,
        comparisonFamilyCoefficient frames hq output test machine selected kind term *
          comparisonFamilyCellProduct frames hq machine selected term b y := by
  let selectedCoefficient := fun index :
      (M (machine selected)).ReachableSelectedBoundaryAssignments lowerCount higherCount =>
    (frames (machine selected)).selectedBoundaryCoefficient hq ⟨0, by omega⟩
      (output (machine selected)) (test (machine selected)) index.val
  let selectedCells := fun index :
      (M (machine selected)).ReachableSelectedBoundaryAssignments lowerCount higherCount =>
    ∏ height ∈ Finset.Icc 1 (lowerCount + (higherCount + 1)), Targets.windowCellValue (q ^ b)
      (comparisonCellFamily frames hq (q ^ b)
        (selectedOriginalCellAssignment (machine selected)
          (M (machine selected)).tracked.initial index.val height))
      (y selected / (q ^ b : ℕ) ^ height)
  let otherCoefficient := fun (label : {label : Label // label ≠ selected})
      (index : (M (machine label.val)).ReachableBoundaryAssignments (lowerCount + (higherCount + 1))) =>
    (frames (machine label.val)).ordinaryComparisonBoundaryCoefficient hq ⟨0, by omega⟩
      (output (machine label.val)) (test (machine label.val)) (kind label.val) index
  let otherCells := fun (label : {label : Label // label ≠ selected})
      (index : (M (machine label.val)).ReachableBoundaryAssignments (lowerCount + (higherCount + 1))) =>
    ∏ height ∈ Finset.Icc 1 (lowerCount + (higherCount + 1)), Targets.windowCellValue (q ^ b)
      (comparisonCellFamily frames hq (q ^ b)
        (ordinaryOriginalCellAssignment (machine label.val)
          (M (machine label.val)).tracked.initial index.val height))
      (y label.val / (q ^ b : ℕ) ^ height)
  calc
    _ = (∑ index, selectedCoefficient index * selectedCells index) *
        ∏ label : {label : Label // label ≠ selected},
          ∑ index, otherCoefficient label index * otherCells label index := by
      rw [prod_eq_selected_mul_prod_ne selected]
      apply congrArg₂ (fun x y : ℂ => x * y)
      · simpa only [hkind, ResetFrame.comparisonOutputRow] using
          comparisonNaturalBalanced_eq_selectedCellFamily frames hq (machine selected)
            (output (machine selected)) (test (machine selected)) (hzero (machine selected))
            b lowerCount higherCount (y selected) (hy selected) (hrange selected)
      · apply Finset.prod_congr rfl
        intro label _
        exact comparisonNaturalOutput_eq_ordinaryCellFamily frames hq (machine label.val)
          (output (machine label.val)) (test (machine label.val)) (hzero (machine label.val))
          (kind label.val) b (lowerCount + (higherCount + 1)) (y label.val)
          (hy label.val) (hrange label.val)
    _ = _ := by
      rw [Fintype.prod_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro selectedIndex _
      apply Finset.sum_congr rfl
      intro otherIndices _
      rw [comparisonFamilyCellProduct_selected frames hq]
      change (selectedCoefficient selectedIndex * selectedCells selectedIndex) *
          (∏ label, otherCoefficient label (otherIndices label) * otherCells label (otherIndices label)) =
        (selectedCoefficient selectedIndex * ∏ label, otherCoefficient label (otherIndices label)) *
          (selectedCells selectedIndex * ∏ label, otherCells label (otherIndices label))
      rw [Finset.prod_mul_distrib]
      ring

end
end GelfondSarnak.Automata
