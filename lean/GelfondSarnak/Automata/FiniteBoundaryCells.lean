import GelfondSarnak.Automata.OrdinaryNaturalWindows
import GelfondSarnak.Automata.ComparisonCellFamily

/-!
# Exact boundary expansions in the fixed finite original cell family

Each existing window height receives precisely one of the actual finite
family indices. The selected boundary receives one centered table; all
other boundary transitions receive ordinary tables. The assignment has
no dependence on any real input, scale or inner word variable.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- The actual fixed family assignment at each original ordinary height. -/
def ordinaryBoundaryCellAssignment (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {r : ℕ}
    (states : Fin r → Automaton.ImageState (S := S machine))
    (h : Fin r) : Fin (Fintype.card (ComparisonCellIndex S)) :=
  comparisonCellIndex machine
    ((Fin.cons incoming states : Fin (r + 1) → Automaton.ImageState (S := S machine)) h.castSucc)
    (states h) .ordinary

/-- The actual fixed family assignment with one selected centered height. -/
def selectedBoundaryCellAssignment (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {lowerCount higherCount : ℕ}
    (index : ResetFrame.SelectedBoundaryIndex (S machine) lowerCount higherCount) :
    Fin (lowerCount + (higherCount + 1)) → Fin (Fintype.card (ComparisonCellIndex S)) :=
  Fin.append (ordinaryBoundaryCellAssignment machine incoming index.1)
    (Fin.cons
      (comparisonCellIndex machine (Automaton.ordinaryBoundaryExit incoming index.1)
        index.2.1 .centered)
      (ordinaryBoundaryCellAssignment machine index.2.1 index.2.2))

/-- Paper: b:aut-comparison, window:substitution. Reading the
finite family at the original ordinary assignments gives exactly the
actual ordinary boundary weight on the unchanged real windows. -/
theorem prod_ordinaryBoundaryCellAssignment (hq : 2 ≤ q) (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {r : ℕ}
    (states : Fin r → Automaton.ImageState (S := S machine)) (b : ℕ) (y : ℝ) :
    (∏ h : Fin r, Targets.windowCellValue (q ^ b)
      (comparisonCellFamily frames hq (q ^ b) (ordinaryBoundaryCellAssignment machine incoming states h))
      (y / (q ^ b : ℕ) ^ (h.val + 1))) =
      (M machine).ordinaryBoundaryWeight incoming
        (fun h : Fin r => comparisonRealWindowWord hq b y h.val) states := by
  apply Finset.prod_congr rfl
  intro h _
  unfold Targets.windowCellValue ordinaryBoundaryCellAssignment
  rw [comparisonCellFamily_ordinary]
  rfl

/-- Paper: b:aut-comparison. Every lower original height keeps
its ordinary table with the same incoming and outgoing boundary pairs. -/
theorem selectedBoundaryCellAssignment_lower (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {lowerCount higherCount : ℕ}
    (index : ResetFrame.SelectedBoundaryIndex (S machine) lowerCount higherCount)
    (h : Fin lowerCount) :
    selectedBoundaryCellAssignment machine incoming index (h.castAdd (higherCount + 1)) =
      ordinaryBoundaryCellAssignment machine incoming index.1 h := by
  exact Fin.append_left' _ _ _

/-- Paper: b:aut-comparison. The one selected original height
receives exactly one centered table and no duplicate table or label. -/
theorem selectedBoundaryCellAssignment_selected (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {lowerCount higherCount : ℕ}
    (index : ResetFrame.SelectedBoundaryIndex (S machine) lowerCount higherCount) :
    selectedBoundaryCellAssignment machine incoming index (Fin.natAdd lowerCount 0) =
      comparisonCellIndex machine (Automaton.ordinaryBoundaryExit incoming index.1)
        index.2.1 .centered := by
  simp only [selectedBoundaryCellAssignment, Fin.append_right, Fin.cons_zero]

/-- Paper: b:aut-comparison. Every higher original height
keeps its ordinary table, even after the selected centered transition. -/
theorem selectedBoundaryCellAssignment_higher (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {lowerCount higherCount : ℕ}
    (index : ResetFrame.SelectedBoundaryIndex (S machine) lowerCount higherCount)
    (h : Fin higherCount) :
    selectedBoundaryCellAssignment machine incoming index (Fin.natAdd lowerCount h.succ) =
      ordinaryBoundaryCellAssignment machine index.2.1 index.2.2 h := by
  simp only [selectedBoundaryCellAssignment, Fin.append_right, Fin.cons_succ]

/-- Paper: b:aut-comparison, window:substitution. The complete
selected weight is the product of exactly one fixed-family cell at each
original height. The selected table remains a single centered factor. -/
theorem prod_selectedBoundaryCellAssignment (hq : 2 ≤ q) (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {lowerCount higherCount : ℕ}
    (index : ResetFrame.SelectedBoundaryIndex (S machine) lowerCount higherCount)
    (b : ℕ) (y : ℝ) :
    (∏ h : Fin (lowerCount + (higherCount + 1)), Targets.windowCellValue (q ^ b)
      (comparisonCellFamily frames hq (q ^ b) (selectedBoundaryCellAssignment machine incoming index h))
      (y / (q ^ b : ℕ) ^ (h.val + 1))) =
      (frames machine).selectedBoundaryWeight hq incoming
        (fun h : Fin lowerCount => comparisonRealWindowWord hq b y h.val)
        (comparisonRealWindowWord hq b y lowerCount)
        (fun h : Fin higherCount => comparisonRealWindowWord hq b y (lowerCount + 1 + h.val))
        index := by
  rw [Fin.prod_univ_add]
  simp only [selectedBoundaryCellAssignment, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  rw [prod_ordinaryBoundaryCellAssignment frames hq]
  unfold Targets.windowCellValue ordinaryBoundaryCellAssignment
  rw [comparisonCellFamily_centered]
  simp_rw [comparisonCellFamily_ordinary]
  simp only [ResetFrame.selectedBoundaryWeight, Automaton.ordinaryBoundaryWeight,
    ResetFrame.windowEntryTable, Bool.false_eq_true, if_false, if_true, conjugatePow,
    comparisonRealWindowWord, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro h _
  congr 5
  omega

/-- Extend the same finite original-height assignment to natural heights.
The fallback is never used in the original window product. -/
def originalHeightAssignment {count r : ℕ} (fallback : Fin count)
    (assignment : Fin r → Fin count) (height : ℕ) : Fin count :=
  if h : 1 ≤ height ∧ height ≤ r then assignment ⟨height - 1, by omega⟩ else fallback

/-- Paper: window:substitution. Every actual original
height recovers exactly its zero-based finite assignment. -/
theorem originalHeightAssignment_succ {count r : ℕ} (fallback : Fin count)
    (assignment : Fin r → Fin count) (h : Fin r) :
    originalHeightAssignment fallback assignment (h.val + 1) = assignment h := by
  unfold originalHeightAssignment
  rw [dif_pos (by omega)]
  congr 1

/-- Paper: window:substitution. The exact finite window
product is the original product on natural heights one through `r`.
Only its index notation changes; no new label or height is inserted. -/
theorem prod_originalHeightAssignment {count r : ℕ} (fallback : Fin count)
    (assignment : Fin r → Fin count) (value : ℕ → Fin count → ℂ) :
    (∏ h : Fin r, value (h.val + 1) (assignment h)) =
      ∏ height ∈ Finset.Icc 1 r,
        value height (originalHeightAssignment fallback assignment height) := by
  refine Finset.prod_bij (fun h _ => h.val + 1) ?_ ?_ ?_ ?_
  · intro h _
    simp only [Finset.mem_Icc]
    omega
  · intro h _ k _ heq
    apply Fin.ext
    omega
  · intro height hheight
    simp only [Finset.mem_Icc] at hheight
    refine ⟨⟨height - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp
    omega
  · intro h _
    rw [originalHeightAssignment_succ]

/-- The ordinary finite-family assignment on the original natural heights. -/
def ordinaryOriginalCellAssignment (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {r : ℕ}
    (states : Fin r → Automaton.ImageState (S := S machine)) :
    ℕ → Fin (Fintype.card (ComparisonCellIndex S)) :=
  originalHeightAssignment (comparisonCellIndex machine incoming incoming .constantOne)
    (ordinaryBoundaryCellAssignment machine incoming states)

/-- The selected finite-family assignment on the original natural heights. -/
def selectedOriginalCellAssignment (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {lowerCount higherCount : ℕ}
    (index : ResetFrame.SelectedBoundaryIndex (S machine) lowerCount higherCount) :
    ℕ → Fin (Fintype.card (ComparisonCellIndex S)) :=
  originalHeightAssignment (comparisonCellIndex machine incoming incoming .constantOne)
    (selectedBoundaryCellAssignment machine incoming index)

/-- Paper: b:aut-comparison, window:substitution. The ordinary
weight is exactly the fixed-family product on the original natural heights. -/
theorem ordinaryBoundaryWeight_eq_originalCellProduct (hq : 2 ≤ q) (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {r : ℕ}
    (states : Fin r → Automaton.ImageState (S := S machine)) (b : ℕ) (y : ℝ) :
    (M machine).ordinaryBoundaryWeight incoming
        (fun h : Fin r => comparisonRealWindowWord hq b y h.val) states =
      ∏ height ∈ Finset.Icc 1 r, Targets.windowCellValue (q ^ b)
        (comparisonCellFamily frames hq (q ^ b)
          (ordinaryOriginalCellAssignment machine incoming states height))
        (y / (q ^ b : ℕ) ^ height) := by
  rw [← prod_ordinaryBoundaryCellAssignment frames hq machine incoming states b y]
  exact prod_originalHeightAssignment
    (comparisonCellIndex machine incoming incoming .constantOne)
    (ordinaryBoundaryCellAssignment machine incoming states)
    (fun height choice => Targets.windowCellValue (q ^ b)
      (comparisonCellFamily frames hq (q ^ b) choice) (y / (q ^ b : ℕ) ^ height))

/-- Paper: b:aut-comparison, window:substitution. The selected
weight is exactly one fixed-family factor at each original natural height,
with the centered table at the original selected height. -/
theorem selectedBoundaryWeight_eq_originalCellProduct (hq : 2 ≤ q) (machine : Index)
    (incoming : Automaton.ImageState (S := S machine)) {lowerCount higherCount : ℕ}
    (index : ResetFrame.SelectedBoundaryIndex (S machine) lowerCount higherCount)
    (b : ℕ) (y : ℝ) :
    (frames machine).selectedBoundaryWeight hq incoming
        (fun h : Fin lowerCount => comparisonRealWindowWord hq b y h.val)
        (comparisonRealWindowWord hq b y lowerCount)
        (fun h : Fin higherCount => comparisonRealWindowWord hq b y (lowerCount + 1 + h.val)) index =
      ∏ height ∈ Finset.Icc 1 (lowerCount + (higherCount + 1)), Targets.windowCellValue (q ^ b)
        (comparisonCellFamily frames hq (q ^ b)
          (selectedOriginalCellAssignment machine incoming index height))
        (y / (q ^ b : ℕ) ^ height) := by
  rw [← prod_selectedBoundaryCellAssignment frames hq machine incoming index b y]
  exact prod_originalHeightAssignment
    (comparisonCellIndex machine incoming incoming .constantOne)
    (selectedBoundaryCellAssignment machine incoming index)
    (fun height choice => Targets.windowCellValue (q ^ b)
      (comparisonCellFamily frames hq (q ^ b) choice) (y / (q ^ b : ℕ) ^ height))

/-- Paper: b:aut-comparison, window:substitution. Each actual
ordinary natural output is a finite expansion using exactly the common
fixed cell family on the original natural heights. -/
theorem comparisonNaturalOutput_eq_ordinaryCellFamily {A : Type*} [Fintype A]
    (hq : 2 ≤ q) (machine : Index) (output : S machine → A) (test : A → ℂ)
    (hzero : ∀ s, output ((M machine).step ⟨0, by omega⟩ s) = output s)
    (kind : ComparisonRowKind) (b r : ℕ) (y : ℝ) (hy : 0 ≤ ⌊y⌋)
    (hrange : ⌊y⌋.toNat < q ^ (b * r)) :
    (M machine).tracked.lsdOutput hq
        ((frames machine).comparisonOutputRow hq ⟨0, by omega⟩ output test kind) ⌊y⌋.toNat =
      ∑ index : (M machine).ReachableBoundaryAssignments r,
        (frames machine).ordinaryComparisonBoundaryCoefficient hq ⟨0, by omega⟩ output test kind index *
          ∏ height ∈ Finset.Icc 1 r, Targets.windowCellValue (q ^ b)
            (comparisonCellFamily frames hq (q ^ b)
              (ordinaryOriginalCellAssignment machine (M machine).tracked.initial index.val height))
            (y / (q ^ b : ℕ) ^ height) := by
  rw [(frames machine).comparisonNaturalOutput_eq_ordinary_realWindows hq output test hzero
    kind b r y hy hrange]
  apply Finset.sum_congr rfl
  intro index _
  rw [ordinaryBoundaryWeight_eq_originalCellProduct frames hq machine]
  exact mul_comm _ _

/-- Paper: b:aut-comparison, window:substitution. The actual
selected balanced natural output is a finite expansion in the same fixed
cell family, with one selected centered table and all original heights. -/
theorem comparisonNaturalBalanced_eq_selectedCellFamily {A : Type*} [Fintype A]
    (hq : 2 ≤ q) (machine : Index) (output : S machine → A) (test : A → ℂ)
    (hzero : ∀ s, output ((M machine).step ⟨0, by omega⟩ s) = output s)
    (b lowerCount higherCount : ℕ) (y : ℝ) (hy : 0 ≤ ⌊y⌋)
    (hrange : ⌊y⌋.toNat < q ^ (b * (lowerCount + (higherCount + 1)))) :
    (M machine).tracked.lsdOutput hq
        ((frames machine).comparisonBalancedRow hq ⟨0, by omega⟩ output test) ⌊y⌋.toNat =
      ∑ index : (M machine).ReachableSelectedBoundaryAssignments lowerCount higherCount,
        (frames machine).selectedBoundaryCoefficient hq ⟨0, by omega⟩ output test index.val *
          ∏ height ∈ Finset.Icc 1 (lowerCount + (higherCount + 1)), Targets.windowCellValue (q ^ b)
            (comparisonCellFamily frames hq (q ^ b)
              (selectedOriginalCellAssignment machine (M machine).tracked.initial index.val height))
            (y / (q ^ b : ℕ) ^ height) := by
  rw [(frames machine).comparisonNaturalBalanced_eq_selected_realWindows hq output test hzero
    b lowerCount higherCount y hy hrange]
  apply Finset.sum_congr rfl
  intro index _
  rw [selectedBoundaryWeight_eq_originalCellProduct frames hq machine]
  exact mul_comm _ _

end
end GelfondSarnak.Automata
