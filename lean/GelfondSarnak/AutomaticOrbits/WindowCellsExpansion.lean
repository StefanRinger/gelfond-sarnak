import GelfondSarnak.AutomaticOrbits.Statements
import GelfondSarnak.Automata.FiniteBoundaryCells
import GelfondSarnak.Automata.ComparisonFamilyParity
import GelfondSarnak.Automata.OriginalRetainedWindows
import GelfondSarnak.Local.OriginalUpperNonempty

/-!
# Multi-base boundary-state expansions and retained tests

Paper, §`b:comparison-reduction`: "Use the exact boundary-state expansion of the proof of
Theorem `b:aut-comparison`, specifically `(b:aut-centred-insertion)`. Telescope first, centre only
the selected balanced factor in group `g`, and use ordinary tracked-pair transitions with terminal
difference rows for every other balanced factor. [...] There is one cell function per existing
label and height." The multi-base version: every label `(g, a, j)` carries the automaton of its
base `a`, read in windows of its own radix `localBaseRadix a = q_a^{l_a}`.

* `cmpRow`: the tracked comparison row (original, structured or half balanced) of base `c`.
* `cmp_rowProduct_eq_expansion`: the product of the label rows at the floors of arbitrary real
  inputs in the window range is an exact finite sum of terminal coefficients times products of
  cell tables (`windowSubstitutedProduct` form), with the centred table at the reference label.
* `cmp_periodic_rowProduct_eq_expansion`: the same for the periodic extension modulo the full
  window range, for arbitrary real inputs (Paper: "Every window product is extended
  periodically modulo its full range").
* `cmp_exists_eventual_retained_test`: the retained-window test for these tables only needs the
  base of the reference label (Paper: Lemma `b:z1-cells` with Lemma `b:finite-window`).

This file belongs to the shared multi-base cell files `AutomaticOrbits/WindowCells*.lean`.
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata Targets Local Parameters

/-! ## Output alphabets -/

/-- The finite output alphabet `Set.range o` of a complex output row. -/
abbrev CmpAlphabet {S : Type} (o : S → ℂ) := Set.range o

/-- The canonical state-to-alphabet map (copy of `AutomataComparison.comparisonOutputMap`). -/
def cmpOutputMap {S : Type} (o : S → ℂ) (s : S) : CmpAlphabet o := ⟨o s, s, rfl⟩

/-- The canonical scalar readout (copy of `AutomataComparison.comparisonOutputTest`). -/
def cmpOutputTest {S : Type} (o : S → ℂ) (letter : CmpAlphabet o) : ℂ := letter.val

theorem cmpOutputTest_map {S : Type} (o : S → ℂ) (s : S) :
    cmpOutputTest o (cmpOutputMap o s) = o s := rfl

theorem norm_cmpOutputTest_le {S : Type} (o : S → ℂ) (ho : ∀ s, ‖o s‖ ≤ 1)
    (letter : CmpAlphabet o) : ‖cmpOutputTest o letter‖ ≤ 1 := by
  obtain ⟨s, hs⟩ := letter.property
  simpa only [cmpOutputTest, ← hs] using ho s

theorem cmpOutputMap_zero_invariant {q : ℕ} {S : Type} (M : Automaton q S) (hq : 2 ≤ q)
    (o : S → ℂ) (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s) (s : S) :
    cmpOutputMap o (M.step ⟨0, by omega⟩ s) = cmpOutputMap o s :=
  Subtype.ext (hzero s)

theorem cmp_paddedWordLaw_expectation {q : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    {M : Automaton q S} (F : ResetFrame M) (hq : 2 ≤ q) (zero : Fin q) (o : S → ℂ)
    (word : List (Fin q)) :
    (F.paddedWordLaw hq zero (cmpOutputMap o) word).expectation (cmpOutputTest o) =
      F.paddedWordMean hq zero o word := by
  rw [ResetFrame.paddedWordLaw_expectation]
  rfl

/-! ## Rows of one base -/

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
  {S : Fin t → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
  {M : ∀ a, Automaton (q a) (S a)} (F : ∀ a, ResetFrame (M a))

/-- The zero digit of base `c`. -/
abbrev cmpZero (c : Fin t) : Fin (q c) := ⟨0, by have := hq c; omega⟩

/-- The tracked comparison row of base `c` and kind `kind` at the natural input `y`. -/
def cmpRow (o : ∀ a, S a → ℂ) (c : Fin t) (kind : ComparisonRowKind) (y : ℕ) : ℂ :=
  (M c).tracked.lsdOutput (hq c)
    ((F c).comparisonOutputRow (hq c) (cmpZero hq c) (cmpOutputMap (o c)) (cmpOutputTest (o c))
      kind) y

theorem cmpRow_original (o : ∀ a, S a → ℂ) (c : Fin t) (y : ℕ) :
    cmpRow hq F o c .original y = (M c).lsdOutput (hq c) (o c) y := by
  rw [cmpRow, ResetFrame.comparisonOutputRow_lsdOutput]
  rfl

theorem cmpRow_structured (o : ∀ a, S a → ℂ) (c : Fin t) (y : ℕ) :
    cmpRow hq F o c .structured y = autStructuredMean (F c) (hq c) (o c) y := by
  rw [cmpRow, ResetFrame.comparisonOutputRow_lsdOutput]
  exact cmp_paddedWordLaw_expectation (F c) (hq c) _ (o c) _

theorem cmpRow_balanced (o : ∀ a, S a → ℂ) (c : Fin t) (y : ℕ) :
    cmpRow hq F o c .balanced y = autBalanced (F c) (hq c) (o c) y / 2 := by
  rw [cmpRow, ResetFrame.comparisonOutputRow_lsdOutput]
  dsimp only
  rw [cmp_paddedWordLaw_expectation (F c) (hq c) _ (o c) _]
  rfl

theorem norm_cmpRow_le (o : ∀ a, S a → ℂ) (ho : ∀ a s, ‖o a s‖ ≤ 1) (c : Fin t)
    (kind : ComparisonRowKind) (y : ℕ) : ‖cmpRow hq F o c kind y‖ ≤ 1 := by
  have hA : ‖(M c).lsdOutput (hq c) (o c) y‖ ≤ 1 := ho c _
  have hV : ‖autStructuredMean (F c) (hq c) (o c) y‖ ≤ 1 :=
    (F c).norm_paddedWordMean_le (hq c) _ (o c) 1 (ho c) _
  cases kind with
  | original => rw [cmpRow_original]; exact hA
  | structured => rw [cmpRow_structured]; exact hV
  | balanced =>
    rw [cmpRow_balanced, autBalanced, norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have := norm_sub_le ((M c).lsdOutput (hq c) (o c) y) (autStructuredMean (F c) (hq c) (o c) y)
    linarith

/-! ## Expansions of one label -/

/-- Unit-indexed frames of base `c`, to apply the single-base expansions. -/
abbrev cmpUnitFrames (c : Fin t) : Unit → ResetFrame (M c) := fun _ => F c

/-- Paper: `b:aut-comparison`, ordinary boundary expansion at an arbitrary radix power `Q`. -/
theorem cmp_ordinary_expansion (o : ∀ a, S a → ℂ)
    (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s) (c : Fin t)
    (kind : ComparisonRowKind) (Q b r : ℕ) (hQ : Q = q c ^ b) (y : ℝ) (hy : 0 ≤ ⌊y⌋)
    (hrange : ⌊y⌋ < (Q : ℤ) ^ r) :
    cmpRow hq F o c kind ⌊y⌋.toNat =
      ∑ index : (M c).ReachableBoundaryAssignments r,
        (F c).ordinaryComparisonBoundaryCoefficient (hq c) (cmpZero hq c) (cmpOutputMap (o c))
            (cmpOutputTest (o c)) kind index *
          ∏ height ∈ Finset.Icc 1 r, windowCellValue Q
            (comparisonCellFamily (cmpUnitFrames F c) (hq c) Q
              (ordinaryOriginalCellAssignment (S := fun _ : Unit => S c) () (M c).tracked.initial
                index.val height))
            (y / (Q : ℝ) ^ height) := by
  subst hQ
  have hrange' : ⌊y⌋.toNat < q c ^ (b * r) := by
    have hcast : ((⌊y⌋.toNat : ℕ) : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hy
    have hp : (((q c ^ b : ℕ) : ℤ)) ^ r = ((q c ^ (b * r) : ℕ) : ℤ) := by
      simp only [pow_mul, Nat.cast_pow]
    rw [hp, ← hcast] at hrange
    exact_mod_cast hrange
  exact comparisonNaturalOutput_eq_ordinaryCellFamily (cmpUnitFrames F c) (hq c) ()
    (cmpOutputMap (o c)) (cmpOutputTest (o c))
    (cmpOutputMap_zero_invariant (M c) (hq c) (o c) (hzero c)) kind b r y hy hrange'

/-- Paper: `(b:aut-centred-insertion)`, the selected (centred) balanced expansion at an
arbitrary radix power `Q`. -/
theorem cmp_selected_expansion (o : ∀ a, S a → ℂ)
    (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s) (c : Fin t)
    (Q b lowerCount higherCount : ℕ) (hQ : Q = q c ^ b) (y : ℝ) (hy : 0 ≤ ⌊y⌋)
    (hrange : ⌊y⌋ < (Q : ℤ) ^ (lowerCount + (higherCount + 1))) :
    cmpRow hq F o c .balanced ⌊y⌋.toNat =
      ∑ index : (M c).ReachableSelectedBoundaryAssignments lowerCount higherCount,
        (F c).selectedBoundaryCoefficient (hq c) (cmpZero hq c) (cmpOutputMap (o c))
            (cmpOutputTest (o c)) index.val *
          ∏ height ∈ Finset.Icc 1 (lowerCount + (higherCount + 1)), windowCellValue Q
            (comparisonCellFamily (cmpUnitFrames F c) (hq c) Q
              (selectedOriginalCellAssignment (S := fun _ : Unit => S c) () (M c).tracked.initial
                index.val height))
            (y / (Q : ℝ) ^ height) := by
  subst hQ
  have hrange' : ⌊y⌋.toNat < q c ^ (b * (lowerCount + (higherCount + 1))) := by
    have hcast : ((⌊y⌋.toNat : ℕ) : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hy
    have hp : (((q c ^ b : ℕ) : ℤ)) ^ (lowerCount + (higherCount + 1)) =
        ((q c ^ (b * (lowerCount + (higherCount + 1))) : ℕ) : ℤ) := by
      simp only [pow_mul, Nat.cast_pow]
    rw [hp, ← hcast] at hrange
    exact_mod_cast hrange
  exact comparisonNaturalBalanced_eq_selectedCellFamily (cmpUnitFrames F c) (hq c) ()
    (cmpOutputMap (o c)) (cmpOutputTest (o c))
    (cmpOutputMap_zero_invariant (M c) (hq c) (o c) (hzero c)) b lowerCount higherCount y hy
    hrange'

/-- Copy of `Automata.prod_eq_selected_mul_prod_ne` with an explicit decidable-equality
instance, so that it matches the instances of the label types used below. -/
theorem cmp_prod_eq_selected_mul_prod_ne {Index : Type*} [Fintype Index] [DecidableEq Index]
    (selected : Index) (value : Index → ℂ) :
    (∏ j, value j) = value selected * ∏ j : {j : Index // j ≠ selected}, value j.val := by
  rw [← Finset.prod_subtype (Finset.univ.erase selected) (fun j => by simp) value]
  exact (Finset.mul_prod_erase Finset.univ value (Finset.mem_univ selected)).symm

/-! ## Multi-base terms and tables -/

variable {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
  (mach : Fin shape.baseCount → Fin t)

/-- The radix exponent `l_a` with `localBaseRadix a = (base a)^{l_a}`. -/
def cmpBaseExponent (a : Fin shape.baseCount) : ℕ :=
  (Int.floor (Real.log (localRadix fixed (localEpsilon fixed) N : ℝ) /
    Real.log (shape.base a : ℝ))).toNat

theorem localBaseRadix_eq_cmpBaseExponent (hbase : ∀ a, shape.base a = q (mach a))
    (a : Fin shape.baseCount) :
    localBaseRadix fixed (localEpsilon fixed) N a = q (mach a) ^ cmpBaseExponent fixed N a := by
  unfold localBaseRadix cmpBaseExponent
  rw [← hbase a]

/-- One boundary term: a selected boundary array for the reference label and an ordinary
boundary array for every other label, each in the automaton of the label's base. -/
abbrev CmpTerm (lowerCount higherCount : ℕ) :=
  (M (mach fixed.reference.2.1)).ReachableSelectedBoundaryAssignments lowerCount higherCount ×
    ((label : {label : LocalLabel shape // label ≠ fixed.reference}) →
      (M (mach label.val.2.1)).ReachableBoundaryAssignments
        (localUpperHeight fixed (localEpsilon fixed) N label.val.2.1))

/-- The cell table of a term at a label and a height. -/
def cmpTermTable {lowerCount higherCount : ℕ}
    (term : CmpTerm (M := M) fixed N mach lowerCount higherCount)
    (label : LocalLabel shape) (height : ℕ) : ℕ → ℂ :=
  if h : label = fixed.reference then
    comparisonCellFamily (cmpUnitFrames F (mach fixed.reference.2.1)) (hq _)
      (localBaseRadix fixed (localEpsilon fixed) N fixed.reference.2.1)
      (selectedOriginalCellAssignment (S := fun _ : Unit => S (mach fixed.reference.2.1)) ()
        (M (mach fixed.reference.2.1)).tracked.initial term.1.val height)
  else
    comparisonCellFamily (cmpUnitFrames F (mach label.2.1)) (hq _)
      (localBaseRadix fixed (localEpsilon fixed) N label.2.1)
      (ordinaryOriginalCellAssignment (S := fun _ : Unit => S (mach label.2.1)) ()
        (M (mach label.2.1)).tracked.initial (term.2 ⟨label, h⟩).val height)

/-- The terminal coefficient of a term, with static conjugation parities per label. -/
def cmpTermCoefficient (o : ∀ a, S a → ℂ) (kind : LocalLabel shape → ComparisonRowKind)
    (parity : LocalLabel shape → ℕ) {lowerCount higherCount : ℕ}
    (term : CmpTerm (M := M) fixed N mach lowerCount higherCount) : ℂ :=
  conjugatePow (parity fixed.reference)
      ((F (mach fixed.reference.2.1)).selectedBoundaryCoefficient (hq _) (cmpZero hq _)
        (cmpOutputMap (o _)) (cmpOutputTest (o _)) term.1.val) *
    ∏ label : {label : LocalLabel shape // label ≠ fixed.reference},
      conjugatePow (parity label.val)
        ((F (mach label.val.2.1)).ordinaryComparisonBoundaryCoefficient (hq _) (cmpZero hq _)
          (cmpOutputMap (o _)) (cmpOutputTest (o _)) (kind label.val) (term.2 label))

theorem norm_cmpTermCoefficient_le (o : ∀ a, S a → ℂ) (ho : ∀ a s, ‖o a s‖ ≤ 1)
    (kind : LocalLabel shape → ComparisonRowKind) (parity : LocalLabel shape → ℕ)
    {lowerCount higherCount : ℕ}
    (term : CmpTerm (M := M) fixed N mach lowerCount higherCount) :
    ‖cmpTermCoefficient hq F fixed N mach o kind parity term‖ ≤ 1 := by
  rw [cmpTermCoefficient, norm_mul, norm_prod, norm_conjugatePow]
  have hsel := (F (mach fixed.reference.2.1)).norm_selectedBoundaryCoefficient_le_one (hq _)
    (cmpZero hq _) (cmpOutputMap (o _)) (cmpOutputTest (o _))
    (norm_cmpOutputTest_le _ (ho _)) term.1.val
  have hoth : (∏ label : {label : LocalLabel shape // label ≠ fixed.reference},
      ‖conjugatePow (parity label.val)
        ((F (mach label.val.2.1)).ordinaryComparisonBoundaryCoefficient (hq _) (cmpZero hq _)
          (cmpOutputMap (o _)) (cmpOutputTest (o _)) (kind label.val) (term.2 label))‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun label _ => by
      rw [norm_conjugatePow]
      exact (F (mach label.val.2.1)).norm_ordinaryComparisonBoundaryCoefficient_le_one (hq _)
        (cmpZero hq _) (cmpOutputMap (o _)) (cmpOutputTest (o _))
        (norm_cmpOutputTest_le _ (ho _)) (kind label.val) (term.2 label))
  simpa only [one_mul] using mul_le_mul hsel hoth (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    zero_le_one

theorem norm_cmpTermTable_le {lowerCount higherCount : ℕ}
    (term : CmpTerm (M := M) fixed N mach lowerCount higherCount)
    (label : LocalLabel shape) (height value : ℕ) :
    ‖cmpTermTable hq F fixed N mach term label height value‖ ≤ 1 := by
  unfold cmpTermTable
  split_ifs
  · exact norm_comparisonCellTable_le_one _ _ _ _ _
  · exact norm_comparisonCellTable_le_one _ _ _ _ _

/-- The number of terms is bounded independently of the scale once all window heights are. -/
theorem card_cmpTerm_le (lowerCount higherCount cap : ℕ)
    (hsel : lowerCount + 1 + higherCount ≤ cap)
    (hcap : ∀ a, localUpperHeight fixed (localEpsilon fixed) N a ≤ cap) :
    Fintype.card (CmpTerm (M := M) fixed N mach lowerCount higherCount) ≤
      ((Finset.univ.sup fun c : Fin t =>
        Fintype.card (Automaton.ImageState (S := S c))) ^ cap) ^
          (Fintype.card (LocalLabel shape) + 1) := by
  let R : ℕ := Finset.univ.sup fun c : Fin t => Fintype.card (Automaton.ImageState (S := S c))
  have hR (c : Fin t) : Fintype.card (Automaton.ImageState (S := S c)) ≤ R :=
    Finset.le_sup (f := fun c : Fin t => Fintype.card (Automaton.ImageState (S := S c)))
      (Finset.mem_univ c)
  have hRpos : 1 ≤ R := by
    have h1 : 1 ≤ Fintype.card (Automaton.ImageState (S := S (mach fixed.reference.2.1))) := by
      have : Nonempty (Automaton.ImageState (S := S (mach fixed.reference.2.1))) :=
        ⟨(M (mach fixed.reference.2.1)).tracked.initial⟩
      exact Fintype.card_pos
    exact h1.trans (hR _)
  have hpow (c : Fin t) (r : ℕ) (hr : r ≤ cap) :
      Fintype.card (Automaton.ImageState (S := S c)) ^ r ≤ R ^ cap :=
    (Nat.pow_le_pow_left (hR c) r).trans (Nat.pow_le_pow_right hRpos hr)
  change Fintype.card (_ × _) ≤ (R ^ cap) ^ (Fintype.card (LocalLabel shape) + 1)
  rw [Fintype.card_prod, Fintype.card_pi]
  have hsub : Fintype.card {label : LocalLabel shape // label ≠ fixed.reference} ≤
      Fintype.card (LocalLabel shape) := Fintype.card_subtype_le _
  have hRc : 1 ≤ R ^ cap := Nat.one_le_pow _ _ hRpos
  calc
    _ ≤ R ^ cap * ∏ _label : {label : LocalLabel shape // label ≠ fixed.reference}, R ^ cap := by
      apply Nat.mul_le_mul
      · exact ((M (mach fixed.reference.2.1)).card_reachableSelectedBoundaryAssignments_le
          lowerCount higherCount).trans (hpow _ _ hsel)
      · exact Finset.prod_le_prod fun label _ =>
          ((M (mach label.val.2.1)).card_reachableBoundaryAssignments_le _).trans
            (hpow _ _ (hcap _))
    _ = (R ^ cap) ^ (Fintype.card {label : LocalLabel shape // label ≠ fixed.reference} + 1) := by
      rw [Finset.prod_const, Finset.card_univ, pow_succ]
      ring
    _ ≤ _ := Nat.pow_le_pow_right hRc (by omega)

/-! ## The exact multi-base expansion -/

/-- Paper: §`b:comparison-reduction`, exact boundary-state expansion. For real inputs with
nonnegative floors inside the window range of their bases, the product of the label rows (with
static parities) is the finite sum of terminal coefficients times the products of cell tables
over all labels and all heights. -/
theorem cmp_rowProduct_eq_expansion (o : ∀ a, S a → ℂ)
    (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (hbase : ∀ a, shape.base a = q (mach a))
    (kind : LocalLabel shape → ComparisonRowKind) (hkind : kind fixed.reference = .balanced)
    (parity : LocalLabel shape → ℕ) (lowerCount higherCount : ℕ)
    (hsel : localUpperHeight fixed (localEpsilon fixed) N fixed.reference.2.1 =
      lowerCount + (higherCount + 1))
    (y : LocalLabel shape → ℝ) (hy : ∀ label, 0 ≤ ⌊y label⌋)
    (hrange : ∀ label, ⌊y label⌋ <
      (localBaseRadix fixed (localEpsilon fixed) N label.2.1 : ℤ) ^
        localUpperHeight fixed (localEpsilon fixed) N label.2.1) :
    (∏ label : LocalLabel shape, conjugatePow (parity label)
      (cmpRow hq F o (mach label.2.1) (kind label) ⌊y label⌋.toNat)) =
      ∑ term : CmpTerm (M := M) fixed N mach lowerCount higherCount,
        cmpTermCoefficient hq F fixed N mach o kind parity term *
          ∏ label : LocalLabel shape,
            ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed (localEpsilon fixed) N label.2.1),
              windowCellValue (localBaseRadix fixed (localEpsilon fixed) N label.2.1)
                (cmpTermTable hq F fixed N mach term label height)
                (y label / (localBaseRadix fixed (localEpsilon fixed) N label.2.1 : ℝ) ^ height) := by
  let ref := fixed.reference
  let Qr := localBaseRadix fixed (localEpsilon fixed) N
  let up := localUpperHeight fixed (localEpsilon fixed) N
  let selCoeff := fun index :
      (M (mach ref.2.1)).ReachableSelectedBoundaryAssignments lowerCount higherCount =>
    conjugatePow (parity ref)
      ((F (mach ref.2.1)).selectedBoundaryCoefficient (hq _) (cmpZero hq _)
        (cmpOutputMap (o _)) (cmpOutputTest (o _)) index.val)
  let selCells := fun index :
      (M (mach ref.2.1)).ReachableSelectedBoundaryAssignments lowerCount higherCount =>
    ∏ height ∈ Finset.Icc 1 (lowerCount + (higherCount + 1)), windowCellValue (Qr ref.2.1)
      (comparisonCellFamily (cmpUnitFrames F (mach ref.2.1)) (hq _) (Qr ref.2.1)
        (selectedOriginalCellAssignment (S := fun _ : Unit => S (mach ref.2.1)) ()
          (M (mach ref.2.1)).tracked.initial index.val height))
      (y ref / (Qr ref.2.1 : ℝ) ^ height)
  let othCoeff := fun (label : {label : LocalLabel shape // label ≠ ref})
      (index : (M (mach label.val.2.1)).ReachableBoundaryAssignments (up label.val.2.1)) =>
    conjugatePow (parity label.val)
      ((F (mach label.val.2.1)).ordinaryComparisonBoundaryCoefficient (hq _) (cmpZero hq _)
        (cmpOutputMap (o _)) (cmpOutputTest (o _)) (kind label.val) index)
  let othCells := fun (label : {label : LocalLabel shape // label ≠ ref})
      (index : (M (mach label.val.2.1)).ReachableBoundaryAssignments (up label.val.2.1)) =>
    ∏ height ∈ Finset.Icc 1 (up label.val.2.1), windowCellValue (Qr label.val.2.1)
      (comparisonCellFamily (cmpUnitFrames F (mach label.val.2.1)) (hq _) (Qr label.val.2.1)
        (ordinaryOriginalCellAssignment (S := fun _ : Unit => S (mach label.val.2.1)) ()
          (M (mach label.val.2.1)).tracked.initial index.val height))
      (y label.val / (Qr label.val.2.1 : ℝ) ^ height)
  calc
    _ = (∑ index, selCoeff index * selCells index) *
        ∏ label : {label : LocalLabel shape // label ≠ ref},
          ∑ index, othCoeff label index * othCells label index := by
      rw [cmp_prod_eq_selected_mul_prod_ne ref]
      apply congrArg₂ (fun x y : ℂ => x * y)
      · have hr := hrange ref
        rw [hsel] at hr
        have h := cmp_selected_expansion hq F o hzero (mach ref.2.1) (Qr ref.2.1)
          (cmpBaseExponent fixed N ref.2.1) lowerCount higherCount
          (localBaseRadix_eq_cmpBaseExponent fixed N mach hbase ref.2.1) (y ref) (hy ref) hr
        have hp := congrArg (conjugatePow (parity ref)) h
        rw [conjugatePow_finite_sum] at hp
        simp_rw [conjugatePow_mul, conjugatePow_originalCellProduct] at hp
        rw [hkind]
        exact hp
      · apply Finset.prod_congr rfl
        intro label _
        have h := cmp_ordinary_expansion hq F o hzero (mach label.val.2.1) (kind label.val)
          (Qr label.val.2.1) (cmpBaseExponent fixed N label.val.2.1) (up label.val.2.1)
          (localBaseRadix_eq_cmpBaseExponent fixed N mach hbase label.val.2.1) (y label.val)
          (hy label.val) (hrange label.val)
        have hp := congrArg (conjugatePow (parity label.val)) h
        rw [conjugatePow_finite_sum] at hp
        simp_rw [conjugatePow_mul, conjugatePow_originalCellProduct] at hp
        exact hp
    _ = _ := by
      rw [Fintype.prod_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro selIndex _
      apply Finset.sum_congr rfl
      intro othIndices _
      rw [cmp_prod_eq_selected_mul_prod_ne ref (fun label : LocalLabel shape =>
        ∏ height ∈ Finset.Icc 1 (up label.2.1), windowCellValue (Qr label.2.1)
          (cmpTermTable hq F fixed N mach (selIndex, othIndices) label height)
          (y label / (Qr label.2.1 : ℝ) ^ height))]
      have hrefTab : (∏ height ∈ Finset.Icc 1 (up ref.2.1), windowCellValue (Qr ref.2.1)
          (cmpTermTable hq F fixed N mach (selIndex, othIndices) ref height)
          (y ref / (Qr ref.2.1 : ℝ) ^ height)) = selCells selIndex := by
        dsimp only [selCells]
        rw [show up ref.2.1 = lowerCount + (higherCount + 1) from hsel]
        apply Finset.prod_congr rfl
        intro height _
        unfold cmpTermTable
        rw [dif_pos rfl]
      have hothTab : (∏ label : {label : LocalLabel shape // label ≠ ref},
          ∏ height ∈ Finset.Icc 1 (up label.val.2.1), windowCellValue (Qr label.val.2.1)
            (cmpTermTable hq F fixed N mach (selIndex, othIndices) label.val height)
            (y label.val / (Qr label.val.2.1 : ℝ) ^ height)) =
          ∏ label, othCells label (othIndices label) := by
        apply Finset.prod_congr rfl
        intro label _
        apply Finset.prod_congr rfl
        intro height _
        unfold cmpTermTable
        rw [dif_neg label.property]
      rw [hrefTab, hothTab]
      change (selCoeff selIndex * selCells selIndex) *
          (∏ label, othCoeff label (othIndices label) * othCells label (othIndices label)) =
        (selCoeff selIndex * ∏ label, othCoeff label (othIndices label)) *
          (selCells selIndex * ∏ label, othCells label (othIndices label))
      rw [Finset.prod_mul_distrib]
      ring

/-! ## Periodic extension modulo the full window range -/

/-- The natural input of the periodic extension: `⌊y⌋` reduced modulo `Q^r`. -/
def cmpPeriodicNat (Q r : ℕ) (y : ℝ) : ℕ := (⌊y⌋ % ((Q : ℤ) ^ r)).toNat

/-- Paper: "Every window product is extended periodically modulo its full range": shifting the
real input by an integer multiple of `Q^r` does not change the cell values at heights `1..r`. -/
theorem windowCellValue_sub_period (Q r h : ℕ) (hQ : 1 ≤ Q) (hh : h ≤ r) (cell : ℕ → ℂ)
    (y : ℝ) (k : ℤ) :
    windowCellValue Q cell ((y - (k : ℝ) * (Q : ℝ) ^ r) / (Q : ℝ) ^ h) =
      windowCellValue Q cell (y / (Q : ℝ) ^ h) := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hpow : (Q : ℝ) ^ h ≠ 0 := pow_ne_zero _ hQpos.ne'
  have hsplit : (y - (k : ℝ) * (Q : ℝ) ^ r) / (Q : ℝ) ^ h =
      y / (Q : ℝ) ^ h - ((k * (Q : ℤ) ^ (r - h) : ℤ) : ℝ) := by
    have hr : (Q : ℝ) ^ r = (Q : ℝ) ^ h * (Q : ℝ) ^ (r - h) := by
      rw [← pow_add, Nat.add_sub_cancel' hh]
    rw [hr]
    push_cast
    field_simp
  unfold windowCellValue windowReadout
  rw [hsplit, Int.fract_sub_intCast]

/-- The floor of the reduced real input is the reduced floor. -/
theorem cmp_floor_periodic (Q r : ℕ) (y : ℝ) :
    ⌊y - ((⌊y⌋ / ((Q : ℤ) ^ r) : ℤ) : ℝ) * (Q : ℝ) ^ r⌋ = ⌊y⌋ % ((Q : ℤ) ^ r) := by
  have hcast : ((⌊y⌋ / ((Q : ℤ) ^ r) : ℤ) : ℝ) * (Q : ℝ) ^ r =
      (((⌊y⌋ / ((Q : ℤ) ^ r)) * (Q : ℤ) ^ r : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, Int.floor_sub_intCast, Int.emod_def]
  ring

/-- Paper: §`b:comparison-reduction`, the exact expansion of the periodically extended row
product at arbitrary real inputs. -/
theorem cmp_periodic_rowProduct_eq_expansion (o : ∀ a, S a → ℂ)
    (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (hbase : ∀ a, shape.base a = q (mach a))
    (kind : LocalLabel shape → ComparisonRowKind) (hkind : kind fixed.reference = .balanced)
    (parity : LocalLabel shape → ℕ) (lowerCount higherCount : ℕ)
    (hsel : localUpperHeight fixed (localEpsilon fixed) N fixed.reference.2.1 =
      lowerCount + (higherCount + 1))
    (y : LocalLabel shape → ℝ) :
    (∏ label : LocalLabel shape, conjugatePow (parity label)
      (cmpRow hq F o (mach label.2.1) (kind label)
        (cmpPeriodicNat (localBaseRadix fixed (localEpsilon fixed) N label.2.1)
          (localUpperHeight fixed (localEpsilon fixed) N label.2.1) (y label)))) =
      ∑ term : CmpTerm (M := M) fixed N mach lowerCount higherCount,
        cmpTermCoefficient hq F fixed N mach o kind parity term *
          ∏ label : LocalLabel shape,
            ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed (localEpsilon fixed) N label.2.1),
              windowCellValue (localBaseRadix fixed (localEpsilon fixed) N label.2.1)
                (cmpTermTable hq F fixed N mach term label height)
                (y label / (localBaseRadix fixed (localEpsilon fixed) N label.2.1 : ℝ) ^ height) := by
  let Qr := localBaseRadix fixed (localEpsilon fixed) N
  let up := localUpperHeight fixed (localEpsilon fixed) N
  have hQ (a : Fin shape.baseCount) : 1 ≤ Qr a := by
    have h := localBaseRadix_eq_cmpBaseExponent fixed N mach hbase a
    change Qr a = _ at h
    rw [h]
    exact Nat.one_le_pow _ _ (by have := hq (mach a); omega)
  let y' : LocalLabel shape → ℝ := fun label =>
    y label - ((⌊y label⌋ / ((Qr label.2.1 : ℤ) ^ up label.2.1) : ℤ) : ℝ) *
      (Qr label.2.1 : ℝ) ^ up label.2.1
  have hfloor (label : LocalLabel shape) :
      ⌊y' label⌋ = ⌊y label⌋ % ((Qr label.2.1 : ℤ) ^ up label.2.1) :=
    cmp_floor_periodic (Qr label.2.1) (up label.2.1) (y label)
  have hpowpos (label : LocalLabel shape) : (0 : ℤ) < (Qr label.2.1 : ℤ) ^ up label.2.1 :=
    pow_pos (by exact_mod_cast (hQ label.2.1)) _
  have hy' (label : LocalLabel shape) : 0 ≤ ⌊y' label⌋ := by
    rw [hfloor]
    exact Int.emod_nonneg _ (hpowpos label).ne'
  have hrange' (label : LocalLabel shape) :
      ⌊y' label⌋ < (Qr label.2.1 : ℤ) ^ up label.2.1 := by
    rw [hfloor]
    exact Int.emod_lt_of_pos _ (hpowpos label)
  have hexp := cmp_rowProduct_eq_expansion hq F fixed N mach o hzero hbase kind hkind parity
    lowerCount higherCount hsel y' hy' hrange'
  have hlhs : (∏ label : LocalLabel shape, conjugatePow (parity label)
      (cmpRow hq F o (mach label.2.1) (kind label)
        (cmpPeriodicNat (Qr label.2.1) (up label.2.1) (y label)))) =
      ∏ label : LocalLabel shape, conjugatePow (parity label)
        (cmpRow hq F o (mach label.2.1) (kind label) ⌊y' label⌋.toNat) := by
    apply Finset.prod_congr rfl
    intro label _
    rw [hfloor]
    rfl
  change (∏ label : LocalLabel shape, conjugatePow (parity label)
      (cmpRow hq F o (mach label.2.1) (kind label)
        (cmpPeriodicNat (Qr label.2.1) (up label.2.1) (y label)))) = _
  rw [hlhs, hexp]
  apply Finset.sum_congr rfl
  intro term _
  congr 1
  apply Finset.prod_congr rfl
  intro label _
  apply Finset.prod_congr rfl
  intro height hheight
  exact windowCellValue_sub_period (Qr label.2.1) (up label.2.1) height (hQ label.2.1)
    (Finset.mem_Icc.mp hheight).2 _ (y label) _

/-! ## The retained-window test -/

/-- In every shape the reference radix is the selected radix. -/
theorem cmp_localBaseRadix_reference (N : ℝ) :
    localBaseRadix fixed (localEpsilon fixed) N fixed.reference.2.1 =
      localRadix fixed (localEpsilon fixed) N := by
  rw [localBaseRadix_eq_repeated, localRadix_eq_selected]
  exact TestGeometry.repeatedRadix_selected (shape.base_ge_two _) N (localEpsilon fixed)

/-- The selected radix is the power of the reference base at the automatic window length. -/
theorem cmp_localRadix_automaticWindowLength {r : ℕ}
    (hbaseRef : shape.base fixed.reference.2.1 = r) (N : ℝ) :
    localRadix fixed (localEpsilon fixed) N = r ^ automaticWindowLength fixed r N := by
  unfold localRadix automaticWindowLength
  rw [hbaseRef]

/-- Paper: Lemma `b:z1-cells` with Lemma `b:finite-window`. The retained-window test holds for
every table family whose retained tables are ordinary or centred entries of the automaton of the
reference base, with genuine image histories and the centred entry at the reference label. Only
the base of the reference label enters (multi-base copy of
`Automata.exists_eventual_original_automata_retained_test`). -/
theorem cmp_exists_eventual_retained_test (c : Fin t)
    (hbaseRef : shape.base fixed.reference.2.1 = q c) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in Filter.atTop, ∀ grid : LocalGrid fixed (localEpsilon fixed) N,
        ∀ cell : LocalLabel shape → ℕ → ℕ → ℂ,
          (∀ label ∈ fixed.retained,
            ∃ (incoming outgoing : Automaton.ImageState (S := S c)) (centered : Bool),
              (M c).HasImageHistory incoming ∧ (label = fixed.reference → centered = true) ∧
              ∀ value, cell label grid.retainedHeight value =
                (F c).windowEntryTable (hq c) centered 0 incoming outgoing
                  (automaticWindowLength fixed (q c) N) value) →
          WindowRetainedTest grid cell saving constant := by
  let cap := Fintype.card (WindowTerminalCopy fixed) * localWindowCap fixed
  obtain ⟨saving, constant, hsaving, hconstant, huniform⟩ :=
    exists_uniform_automata_retained_test (cmpUnitFrames F c) (hq c) cap (cap + 1)
  let budget := max fixed.massBound (2 * originalOffsetArcConstant fixed.offsetBound fixed.massBound)
  have hbudget : 0 < budget := fixed.massBound_pos.trans_le (le_max_left _ _)
  refine ⟨saving, budget * constant, hsaving, mul_pos hbudget hconstant, ?_⟩
  filter_upwards [eventually_local_height_cap fixed] with N hheight
  intro grid cell hentry
  have hcaps := original_lower_population_cards_le (κ := WindowTerminalCopy fixed) grid
    (fun a => (hheight grid a).1)
  have hdimension : windowLowerCubeSize grid ≤ cap + 1 := Nat.add_le_add_right hcaps.2 1
  have hcopied : ∀ j : WindowRetainedIndex grid,
      ∃ (incoming outgoing : Automaton.ImageState (S := S c)) (centered : Bool),
        (M c).HasImageHistory incoming ∧
        (∀ value, cell (retainedPopulationEnum (WindowTerminalCopy fixed) grid j).2.val.1
            (retainedPopulationEnum (WindowTerminalCopy fixed) grid j).2.val.2 value =
          (F c).windowEntryTable (hq c) centered 0 incoming outgoing
            (automaticWindowLength fixed (q c) N) value) ∧
        (j = windowRetainedReference grid → centered = true) := by
    intro j
    let pair := retainedPopulationEnum (WindowTerminalCopy fixed) grid j
    have hp := (Finset.mem_filter.1 pair.2.property).2
    obtain ⟨incoming, outgoing, centered, hh, hc, htab⟩ := hentry pair.2.val.1 hp.1
    refine ⟨incoming, outgoing, centered, hh, ?_, ?_⟩
    · intro value
      change cell pair.2.val.1 pair.2.val.2 value = _
      rw [hp.2]
      exact htab value
    · intro hj
      apply hc
      simp only [pair, hj, windowRetainedReference, retainedPopulationEnum_reference]
  choose incoming outgoing centered history htable hcenter using hcopied
  let parity : WindowRetainedIndex grid → ℕ := fun j =>
    (upperPatternCopies (originalUpperDirections fixed) (originalUpperStageCount fixed)
      (retainedPopulationEnum (WindowTerminalCopy fixed) grid j).1).parity
  apply huniform shape fixed N grid hcaps.1 hdimension (fun _ => ()) cell centered
    (hcenter _ rfl) parity incoming outgoing history (automaticWindowLength fixed (q c) N)
    (cmp_localRadix_automaticWindowLength fixed hbaseRef N)
  intro j value
  simp only [retainedCellTable]
  rw [htable j value]
  rfl

/-- The reference table of a term at the selected height is a centred entry with a genuine
image history. -/
theorem cmpTermTable_reference_entry (hbase : ∀ a, shape.base a = q (mach a))
    {lowerCount higherCount : ℕ}
    (term : CmpTerm (M := M) fixed N mach lowerCount higherCount) :
    ∃ entering exiting : Automaton.ImageState (S := S (mach fixed.reference.2.1)),
      (M (mach fixed.reference.2.1)).HasImageHistory entering ∧
      ∀ value, cmpTermTable hq F fixed N mach term fixed.reference (lowerCount + 1) value =
        (F (mach fixed.reference.2.1)).windowEntryTable (hq _) true 0 entering exiting
          (automaticWindowLength fixed (q (mach fixed.reference.2.1)) N) value := by
  have hin : (M (mach fixed.reference.2.1)).HasImageHistory
      (M (mach fixed.reference.2.1)).tracked.initial :=
    ⟨[], (M (mach fixed.reference.2.1)).image_nil Finset.univ⟩
  obtain ⟨entering, exiting, hhistory, hassign⟩ :=
    selectedOriginalCellAssignment_history (S := fun _ : Unit => S (mach fixed.reference.2.1))
      (M := fun _ => M (mach fixed.reference.2.1)) () (M (mach fixed.reference.2.1)).tracked.initial
      hin term.1 (lowerCount + 1) ⟨by omega, by omega⟩
  refine ⟨entering, exiting, hhistory, fun value => ?_⟩
  have hradix : localBaseRadix fixed (localEpsilon fixed) N fixed.reference.2.1 =
      q (mach fixed.reference.2.1) ^
        automaticWindowLength fixed (q (mach fixed.reference.2.1)) N := by
    rw [cmp_localBaseRadix_reference fixed N]
    exact cmp_localRadix_automaticWindowLength fixed (hbase _) N
  unfold cmpTermTable
  rw [dif_pos rfl, hassign, if_pos rfl, hradix]
  exact comparisonCellFamily_centered (cmpUnitFrames F (mach fixed.reference.2.1)) (hq _) _ ()
    entering exiting value

/-- Paper: Lemma `b:z1-cells`. With the singleton retained set `{reference}` and the selected
height at the reference label, every term of the multi-base expansion passes the retained test,
with one saving and one constant before the scale. -/
theorem cmp_eventually_retained_terms (hbase : ∀ a, shape.base a = q (mach a))
    (hretained : fixed.retained = {fixed.reference}) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in Filter.atTop, ∀ grid : LocalGrid fixed (localEpsilon fixed) N,
        ∀ lowerCount higherCount : ℕ, grid.retainedHeight = lowerCount + 1 →
        ∀ term : CmpTerm (M := M) fixed N mach lowerCount higherCount,
          WindowRetainedTest grid (cmpTermTable hq F fixed N mach term) saving constant := by
  obtain ⟨saving, constant, hsaving, hconstant, hretest⟩ :=
    cmp_exists_eventual_retained_test hq F fixed (mach fixed.reference.2.1) (hbase _)
  refine ⟨saving, constant, hsaving, hconstant, ?_⟩
  filter_upwards [hretest] with N hN
  intro grid lowerCount higherCount hret term
  apply hN grid
  intro label hlabel
  rw [hretained, Finset.mem_singleton] at hlabel
  subst hlabel
  obtain ⟨entering, exiting, hhistory, htab⟩ :=
    cmpTermTable_reference_entry hq F fixed N mach hbase term
  refine ⟨entering, exiting, true, hhistory, fun _ => rfl, fun value => ?_⟩
  rw [hret]
  exact htab value

end GelfondSarnak.AutomaticOrbits
