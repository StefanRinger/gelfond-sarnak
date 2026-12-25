import GelfondSarnak.Automata.ComparisonFamilyHistories

/-!
# Original Type-II conjugations stay in the terminal coefficients

All fixed-family cell tables are real, including centered entries and
the affine signs of removable ordinary entries. The original static
conjugation on each label therefore changes only its terminal coefficient,
without introducing additional family members or window factors.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Local
open scoped BigOperators ComplexConjugate

/-- Paper: b:aut-comparison. The prescribed static conjugation
distributes over the exact finite boundary expansion. -/
theorem conjugatePow_finite_sum {T : Type*} (parity : ℕ) (s : Finset T) (f : T → ℂ) :
    conjugatePow parity (∑ t ∈ s, f t) = ∑ t ∈ s, conjugatePow parity (f t) := by
  induction parity with
  | zero => rfl
  | succ parity ih => simp only [conjugatePow, ih, map_sum]

variable {q : ℕ} {Index Label : Type*} [Fintype Index] [Fintype Label]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- Paper: b:aut-comparison. Every actual fixed-family table
is real, including ordinary removable signs and the constant table. -/
theorem conj_comparisonCellTable (hq : 2 ≤ q) (Q : ℕ)
    (index : ComparisonCellIndex S) (value : ℕ) :
    conj (comparisonCellTable frames hq Q index value) =
      comparisonCellTable frames hq Q index value := by
  rcases index with ⟨machine, incoming, outgoing, kind⟩
  cases kind
  · exact (frames machine).conj_wordEntry hq false incoming outgoing _
  · exact (frames machine).conj_wordEntry hq true incoming outgoing _
  · change conj (ordinaryRemovalSign ((frames machine).wordEntry hq false incoming outgoing _)) = _
    simp only [ordinaryRemovalSign, map_sub, map_mul, map_ofNat, map_one,
      (frames machine).conj_wordEntry hq false incoming outgoing]
    rfl
  · simp [comparisonCellTable]

/-- Paper: b:aut-comparison. Every original static parity
fixes each actual table in the same common finite family. -/
theorem conjugatePow_comparisonCellFamily (hq : 2 ≤ q) (Q : ℕ)
    (index : Fin (Fintype.card (ComparisonCellIndex S))) (value parity : ℕ) :
    conjugatePow parity (comparisonCellFamily frames hq Q index value) =
      comparisonCellFamily frames hq Q index value := by
  induction parity with
  | zero => rfl
  | succ parity ih =>
    rw [conjugatePow, ih]
    exact conj_comparisonCellTable frames hq Q _ value

/-- Paper: b:aut-comparison. Every original labelled cell
product is fixed by static conjugation; only its coefficient changes. -/
theorem conjugatePow_originalCellProduct (hq : 2 ≤ q) (Q r : ℕ)
    (assignment : ℕ → Fin (Fintype.card (ComparisonCellIndex S)))
    (x : ℕ → ℝ) (parity : ℕ) :
    conjugatePow parity (∏ height ∈ Finset.Icc 1 r,
      Targets.windowCellValue Q (comparisonCellFamily frames hq Q (assignment height)) (x height)) =
      ∏ height ∈ Finset.Icc 1 r,
        Targets.windowCellValue Q (comparisonCellFamily frames hq Q (assignment height)) (x height) := by
  rw [conjugatePow_prod]
  apply Finset.prod_congr rfl
  intro height _
  exact conjugatePow_comparisonCellFamily frames hq Q _ _ parity

variable {A : Index → Type*} [∀ j, Fintype (A j)]

/-- The original terminal coefficients with each label's static parity. -/
def comparisonFamilyParityCoefficient (hq : 2 ≤ q) (output : ∀ j, S j → A j)
    (test : ∀ j, A j → ℂ) (machine : Label → Index) (selected : Label)
    (kind : Label → ComparisonRowKind) (parity : Label → ℕ) {lowerCount higherCount : ℕ}
    (term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount) : ℂ :=
  conjugatePow (parity selected)
      ((frames (machine selected)).selectedBoundaryCoefficient hq ⟨0, by omega⟩
        (output (machine selected)) (test (machine selected)) term.1.val) *
    ∏ label : {label : Label // label ≠ selected}, conjugatePow (parity label.val)
      ((frames (machine label.val)).ordinaryComparisonBoundaryCoefficient hq ⟨0, by omega⟩
        (output (machine label.val)) (test (machine label.val)) (kind label.val) (term.2 label))

/-- Paper: b:aut-comparison. Original static Type-II
conjugations preserve the absolute value of every terminal coefficient. -/
theorem norm_comparisonFamilyParityCoefficient (hq : 2 ≤ q)
    (output : ∀ j, S j → A j) (test : ∀ j, A j → ℂ)
    (machine : Label → Index) (selected : Label)
    (kind : Label → ComparisonRowKind) (parity : Label → ℕ) {lowerCount higherCount : ℕ}
    (term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount) :
    ‖comparisonFamilyParityCoefficient frames hq output test machine selected kind parity term‖ =
      ‖comparisonFamilyCoefficient frames hq output test machine selected kind term‖ := by
  simp only [comparisonFamilyParityCoefficient, comparisonFamilyCoefficient,
    norm_mul, norm_prod, norm_conjugatePow]

/-- Paper: b:aut-comparison. The full coefficient budget is
unchanged by the original static conjugations in either arithmetic group. -/
theorem sum_norm_comparisonFamilyParityCoefficient_le (hq : 2 ≤ q)
    (output : ∀ j, S j → A j) (test : ∀ j, A j → ℂ)
    (htest : ∀ j a, ‖test j a‖ ≤ 1) (machine : Label → Index) (selected : Label)
    (kind : Label → ComparisonRowKind) (parity : Label → ℕ) (lowerCount higherCount : ℕ) :
    (∑ term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount,
      ‖comparisonFamilyParityCoefficient frames hq output test machine selected kind parity term‖) ≤
      ∏ label : Label, (Fintype.card (Automaton.ImageState (S := S (machine label))) : ℝ) ^
        (lowerCount + (higherCount + 1)) := by
  simp_rw [norm_comparisonFamilyParityCoefficient]
  exact sum_norm_comparisonFamilyCoefficient_le frames hq output test htest machine selected kind _ _

/-- Paper: b:aut-comparison, window:substitution. The original
static conjugation on each label is carried entirely by the terminal
coefficients of the exact natural-output expansion. The same original
cell assignment, selected centered table and finite family remain. -/
theorem comparisonNaturalProductParity_eq_familyExpansion (hq : 2 ≤ q)
    (output : ∀ j, S j → A j) (test : ∀ j, A j → ℂ)
    (hzero : ∀ j s, output j ((M j).step ⟨0, by omega⟩ s) = output j s)
    (machine : Label → Index) (selected : Label) (kind : Label → ComparisonRowKind)
    (parity : Label → ℕ) (hkind : kind selected = .balanced) (b lowerCount higherCount : ℕ)
    (y : Label → ℝ) (hy : ∀ label, 0 ≤ ⌊y label⌋)
    (hrange : ∀ label, ⌊y label⌋.toNat < q ^ (b * (lowerCount + (higherCount + 1)))) :
    (∏ label : Label, conjugatePow (parity label) ((M (machine label)).tracked.lsdOutput hq
      ((frames (machine label)).comparisonOutputRow hq ⟨0, by omega⟩
        (output (machine label)) (test (machine label)) (kind label)) ⌊y label⌋.toNat)) =
      ∑ term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount,
        comparisonFamilyParityCoefficient frames hq output test machine selected kind parity term *
          comparisonFamilyCellProduct frames hq machine selected term b y := by
  let selectedCoefficient := fun index :
      (M (machine selected)).ReachableSelectedBoundaryAssignments lowerCount higherCount =>
    conjugatePow (parity selected)
      ((frames (machine selected)).selectedBoundaryCoefficient hq ⟨0, by omega⟩
        (output (machine selected)) (test (machine selected)) index.val)
  let selectedCells := fun index :
      (M (machine selected)).ReachableSelectedBoundaryAssignments lowerCount higherCount =>
    ∏ height ∈ Finset.Icc 1 (lowerCount + (higherCount + 1)), Targets.windowCellValue (q ^ b)
      (comparisonCellFamily frames hq (q ^ b)
        (selectedOriginalCellAssignment (machine selected)
          (M (machine selected)).tracked.initial index.val height))
      (y selected / (q ^ b : ℕ) ^ height)
  let otherCoefficient := fun (label : {label : Label // label ≠ selected})
      (index : (M (machine label.val)).ReachableBoundaryAssignments (lowerCount + (higherCount + 1))) =>
    conjugatePow (parity label.val)
      ((frames (machine label.val)).ordinaryComparisonBoundaryCoefficient hq ⟨0, by omega⟩
        (output (machine label.val)) (test (machine label.val)) (kind label.val) index)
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
      · have h := comparisonNaturalBalanced_eq_selectedCellFamily frames hq (machine selected)
          (output (machine selected)) (test (machine selected)) (hzero (machine selected))
          b lowerCount higherCount (y selected) (hy selected) (hrange selected)
        have hp := congrArg (conjugatePow (parity selected)) h
        rw [conjugatePow_finite_sum] at hp
        simp_rw [conjugatePow_mul, conjugatePow_originalCellProduct frames hq] at hp
        simpa only [hkind, ResetFrame.comparisonOutputRow] using hp
      · apply Finset.prod_congr rfl
        intro label _
        have h := comparisonNaturalOutput_eq_ordinaryCellFamily frames hq (machine label.val)
          (output (machine label.val)) (test (machine label.val)) (hzero (machine label.val))
          (kind label.val) b (lowerCount + (higherCount + 1)) (y label.val)
          (hy label.val) (hrange label.val)
        have hp := congrArg (conjugatePow (parity label.val)) h
        rw [conjugatePow_finite_sum] at hp
        simp_rw [conjugatePow_mul, conjugatePow_originalCellProduct frames hq] at hp
        exact hp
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
