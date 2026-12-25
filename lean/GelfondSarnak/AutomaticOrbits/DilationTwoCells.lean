import GelfondSarnak.AutomaticOrbits.DilationRetained
import GelfondSarnak.AutomaticOrbits.WindowCellsExpansion

/-!
# Boundary-state expansions of the two readouts at an arbitrary `ε`

Paper, `appendices/integer-fixed.tex`, "A pure power plus a constant": "At each window the two
actual readouts have arguments `c U(z)/Q_a^h + (C+b_a)/Q_a^h`, `d U(z)/Q_a^h + (C+b_a)/Q_a^h`.
Thus the full product is exact, since the fixed constant is added before the digit extraction.
The reference at the selected height is the `c` factor." and, from the proof's preamble, "All
entries in the other group can be ordinary even for `C` by using its terminal difference row."

The two-readout local theorem `DilTwoReadoutLocalStatement` gives an admissible `ε` that need not
be the tree epsilon `localEpsilon fixed`. The multi-base expansion (`WindowCellsExpansion`) is
stated at `localEpsilon fixed`; its proofs only use that every base radix is a power of its base.

* `c`-readouts (centred entry at the reference label): `DilCTerm`, `dilCTable`, `dilCCoefficient`,
  `card_dilCTerm_le`, `dil_c_rowProduct_eq_expansion`, `dil_c_periodic_rowProduct_eq_expansion`,
  `dilCTable_reference_entry`. These are copies of `CmpTerm`, `cmpTermTable`,
  `cmpTermCoefficient`, `card_cmpTerm_le`, `cmp_rowProduct_eq_expansion`,
  `cmp_periodic_rowProduct_eq_expansion`, `cmpTermTable_reference_entry`
  (`AutomaticOrbits/WindowCellsExpansion.lean`) with `localEpsilon fixed` replaced by an
  arbitrary `epsilon`; `dil_localBaseRadix_reference` is a copy of `cmp_localBaseRadix_reference`.
* `d`-readouts (ordinary cells at every label, terminal rows of any kind): `DilDTerm`,
  `dilDTable`, `dilDCoefficient`, `card_dilDTerm_le`, `dil_d_rowProduct_eq_expansion`,
  `dil_d_periodic_rowProduct_eq_expansion`, `dilDTable_entry` (new).
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata Targets Local Parameters

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
  {S : Fin t → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
  {M : ∀ a, Automaton (q a) (S a)} (F : ∀ a, ResetFrame (M a))

variable {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
  (mach : Fin shape.baseCount → Fin t)

/-- The radix exponent `l_a` with `localBaseRadix a = (base a)^{l_a}`. -/
def dilBaseExponent (a : Fin shape.baseCount) : ℕ :=
  (Int.floor (Real.log (localRadix fixed epsilon N : ℝ) /
    Real.log (shape.base a : ℝ))).toNat

theorem dil_localBaseRadix_eq_exponent (hbase : ∀ a, shape.base a = q (mach a))
    (a : Fin shape.baseCount) :
    localBaseRadix fixed epsilon N a = q (mach a) ^ dilBaseExponent fixed epsilon N a := by
  unfold localBaseRadix dilBaseExponent
  rw [← hbase a]

/-- One boundary term: a selected boundary array for the reference label and an ordinary
boundary array for every other label, each in the automaton of the label's base. -/
abbrev DilCTerm (lowerCount higherCount : ℕ) :=
  (M (mach fixed.reference.2.1)).ReachableSelectedBoundaryAssignments lowerCount higherCount ×
    ((label : {label : LocalLabel shape // label ≠ fixed.reference}) →
      (M (mach label.val.2.1)).ReachableBoundaryAssignments
        (localUpperHeight fixed epsilon N label.val.2.1))

/-- The finite type of `c`-terms (stated as an instance so that products of term types are
found quickly). -/
noncomputable instance instFintypeDilCTerm (lowerCount higherCount : ℕ) :
    Fintype (DilCTerm (M := M) fixed epsilon N mach lowerCount higherCount) :=
  inferInstanceAs (Fintype
    ((M (mach fixed.reference.2.1)).ReachableSelectedBoundaryAssignments lowerCount higherCount ×
      ((label : {label : LocalLabel shape // label ≠ fixed.reference}) →
        (M (mach label.val.2.1)).ReachableBoundaryAssignments
          (localUpperHeight fixed epsilon N label.val.2.1))))

/-- The cell table of a term at a label and a height. -/
def dilCTable {lowerCount higherCount : ℕ}
    (term : DilCTerm (M := M) fixed epsilon N mach lowerCount higherCount)
    (label : LocalLabel shape) (height : ℕ) : ℕ → ℂ :=
  if h : label = fixed.reference then
    comparisonCellFamily (cmpUnitFrames F (mach fixed.reference.2.1)) (hq _)
      (localBaseRadix fixed epsilon N fixed.reference.2.1)
      (selectedOriginalCellAssignment (S := fun _ : Unit => S (mach fixed.reference.2.1)) ()
        (M (mach fixed.reference.2.1)).tracked.initial term.1.val height)
  else
    comparisonCellFamily (cmpUnitFrames F (mach label.2.1)) (hq _)
      (localBaseRadix fixed epsilon N label.2.1)
      (ordinaryOriginalCellAssignment (S := fun _ : Unit => S (mach label.2.1)) ()
        (M (mach label.2.1)).tracked.initial (term.2 ⟨label, h⟩).val height)

/-- The terminal coefficient of a term, with static conjugation parities per label. -/
def dilCCoefficient (o : ∀ a, S a → ℂ) (kind : LocalLabel shape → ComparisonRowKind)
    (parity : LocalLabel shape → ℕ) {lowerCount higherCount : ℕ}
    (term : DilCTerm (M := M) fixed epsilon N mach lowerCount higherCount) : ℂ :=
  conjugatePow (parity fixed.reference)
      ((F (mach fixed.reference.2.1)).selectedBoundaryCoefficient (hq _) (cmpZero hq _)
        (cmpOutputMap (o _)) (cmpOutputTest (o _)) term.1.val) *
    ∏ label : {label : LocalLabel shape // label ≠ fixed.reference},
      conjugatePow (parity label.val)
        ((F (mach label.val.2.1)).ordinaryComparisonBoundaryCoefficient (hq _) (cmpZero hq _)
          (cmpOutputMap (o _)) (cmpOutputTest (o _)) (kind label.val) (term.2 label))

theorem norm_dilCCoefficient_le (o : ∀ a, S a → ℂ) (ho : ∀ a s, ‖o a s‖ ≤ 1)
    (kind : LocalLabel shape → ComparisonRowKind) (parity : LocalLabel shape → ℕ)
    {lowerCount higherCount : ℕ}
    (term : DilCTerm (M := M) fixed epsilon N mach lowerCount higherCount) :
    ‖dilCCoefficient hq F fixed epsilon N mach o kind parity term‖ ≤ 1 := by
  rw [dilCCoefficient, norm_mul, norm_prod, norm_conjugatePow]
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

theorem norm_dilCTable_le {lowerCount higherCount : ℕ}
    (term : DilCTerm (M := M) fixed epsilon N mach lowerCount higherCount)
    (label : LocalLabel shape) (height value : ℕ) :
    ‖dilCTable hq F fixed epsilon N mach term label height value‖ ≤ 1 := by
  unfold dilCTable
  split_ifs
  · exact norm_comparisonCellTable_le_one _ _ _ _ _
  · exact norm_comparisonCellTable_le_one _ _ _ _ _

/-- The number of terms is bounded independently of the scale once all window heights are. -/
theorem card_dilCTerm_le (lowerCount higherCount cap : ℕ)
    (hsel : lowerCount + 1 + higherCount ≤ cap)
    (hcap : ∀ a, localUpperHeight fixed epsilon N a ≤ cap) :
    Fintype.card (DilCTerm (M := M) fixed epsilon N mach lowerCount higherCount) ≤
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
theorem dil_c_rowProduct_eq_expansion (o : ∀ a, S a → ℂ)
    (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (hbase : ∀ a, shape.base a = q (mach a))
    (kind : LocalLabel shape → ComparisonRowKind) (hkind : kind fixed.reference = .balanced)
    (parity : LocalLabel shape → ℕ) (lowerCount higherCount : ℕ)
    (hsel : localUpperHeight fixed epsilon N fixed.reference.2.1 =
      lowerCount + (higherCount + 1))
    (y : LocalLabel shape → ℝ) (hy : ∀ label, 0 ≤ ⌊y label⌋)
    (hrange : ∀ label, ⌊y label⌋ <
      (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^
        localUpperHeight fixed epsilon N label.2.1) :
    (∏ label : LocalLabel shape, conjugatePow (parity label)
      (cmpRow hq F o (mach label.2.1) (kind label) ⌊y label⌋.toNat)) =
      ∑ term : DilCTerm (M := M) fixed epsilon N mach lowerCount higherCount,
        dilCCoefficient hq F fixed epsilon N mach o kind parity term *
          ∏ label : LocalLabel shape,
            ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed epsilon N label.2.1),
              windowCellValue (localBaseRadix fixed epsilon N label.2.1)
                (dilCTable hq F fixed epsilon N mach term label height)
                (y label / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) := by
  let ref := fixed.reference
  let Qr := localBaseRadix fixed epsilon N
  let up := localUpperHeight fixed epsilon N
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
          (dilBaseExponent fixed epsilon N ref.2.1) lowerCount higherCount
          (dil_localBaseRadix_eq_exponent fixed epsilon N mach hbase ref.2.1) (y ref) (hy ref) hr
        have hp := congrArg (conjugatePow (parity ref)) h
        rw [conjugatePow_finite_sum] at hp
        simp_rw [conjugatePow_mul, conjugatePow_originalCellProduct] at hp
        rw [hkind]
        exact hp
      · apply Finset.prod_congr rfl
        intro label _
        have h := cmp_ordinary_expansion hq F o hzero (mach label.val.2.1) (kind label.val)
          (Qr label.val.2.1) (dilBaseExponent fixed epsilon N label.val.2.1) (up label.val.2.1)
          (dil_localBaseRadix_eq_exponent fixed epsilon N mach hbase label.val.2.1) (y label.val)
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
          (dilCTable hq F fixed epsilon N mach (selIndex, othIndices) label height)
          (y label / (Qr label.2.1 : ℝ) ^ height))]
      have hrefTab : (∏ height ∈ Finset.Icc 1 (up ref.2.1), windowCellValue (Qr ref.2.1)
          (dilCTable hq F fixed epsilon N mach (selIndex, othIndices) ref height)
          (y ref / (Qr ref.2.1 : ℝ) ^ height)) = selCells selIndex := by
        dsimp only [selCells]
        rw [show up ref.2.1 = lowerCount + (higherCount + 1) from hsel]
        apply Finset.prod_congr rfl
        intro height _
        unfold dilCTable
        rw [dite_eq_left rfl]
      have hothTab : (∏ label : {label : LocalLabel shape // label ≠ ref},
          ∏ height ∈ Finset.Icc 1 (up label.val.2.1), windowCellValue (Qr label.val.2.1)
            (dilCTable hq F fixed epsilon N mach (selIndex, othIndices) label.val height)
            (y label.val / (Qr label.val.2.1 : ℝ) ^ height)) =
          ∏ label, othCells label (othIndices label) := by
        apply Finset.prod_congr rfl
        intro label _
        apply Finset.prod_congr rfl
        intro height _
        unfold dilCTable
        rw [dite_eq_right label.property]
      rw [hrefTab, hothTab]
      change (selCoeff selIndex * selCells selIndex) *
          (∏ label, othCoeff label (othIndices label) * othCells label (othIndices label)) =
        (selCoeff selIndex * ∏ label, othCoeff label (othIndices label)) *
          (selCells selIndex * ∏ label, othCells label (othIndices label))
      rw [Finset.prod_mul_distrib]
      ring

theorem dil_c_periodic_rowProduct_eq_expansion (o : ∀ a, S a → ℂ)
    (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (hbase : ∀ a, shape.base a = q (mach a))
    (kind : LocalLabel shape → ComparisonRowKind) (hkind : kind fixed.reference = .balanced)
    (parity : LocalLabel shape → ℕ) (lowerCount higherCount : ℕ)
    (hsel : localUpperHeight fixed epsilon N fixed.reference.2.1 =
      lowerCount + (higherCount + 1))
    (y : LocalLabel shape → ℝ) :
    (∏ label : LocalLabel shape, conjugatePow (parity label)
      (cmpRow hq F o (mach label.2.1) (kind label)
        (cmpPeriodicNat (localBaseRadix fixed epsilon N label.2.1)
          (localUpperHeight fixed epsilon N label.2.1) (y label)))) =
      ∑ term : DilCTerm (M := M) fixed epsilon N mach lowerCount higherCount,
        dilCCoefficient hq F fixed epsilon N mach o kind parity term *
          ∏ label : LocalLabel shape,
            ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed epsilon N label.2.1),
              windowCellValue (localBaseRadix fixed epsilon N label.2.1)
                (dilCTable hq F fixed epsilon N mach term label height)
                (y label / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) := by
  let Qr := localBaseRadix fixed epsilon N
  let up := localUpperHeight fixed epsilon N
  have hQ (a : Fin shape.baseCount) : 1 ≤ Qr a := by
    have h := dil_localBaseRadix_eq_exponent fixed epsilon N mach hbase a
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
  have hexp := dil_c_rowProduct_eq_expansion hq F fixed epsilon N mach o hzero hbase kind hkind parity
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
theorem dil_localBaseRadix_reference :
    localBaseRadix fixed epsilon N fixed.reference.2.1 =
      localRadix fixed epsilon N := by
  rw [localBaseRadix_eq_repeated, localRadix_eq_selected]
  exact TestGeometry.repeatedRadix_selected (shape.base_ge_two _) N epsilon

/-- The reference `c`-table of a term at the selected height is a centred entry with a genuine
image history, at the reference radix exponent. -/
theorem dilCTable_reference_entry (hbase : ∀ a, shape.base a = q (mach a))
    {lowerCount higherCount : ℕ}
    (term : DilCTerm (M := M) fixed epsilon N mach lowerCount higherCount) :
    ∃ entering exiting : Automaton.ImageState (S := S (mach fixed.reference.2.1)),
      (M (mach fixed.reference.2.1)).HasImageHistory entering ∧
      ∀ value, dilCTable hq F fixed epsilon N mach term fixed.reference (lowerCount + 1) value =
        (F (mach fixed.reference.2.1)).windowEntryTable (hq _) true 0 entering exiting
          (dilTwoRadixExponent fixed epsilon N) value := by
  have hin : (M (mach fixed.reference.2.1)).HasImageHistory
      (M (mach fixed.reference.2.1)).tracked.initial :=
    ⟨[], (M (mach fixed.reference.2.1)).image_nil Finset.univ⟩
  obtain ⟨entering, exiting, hhistory, hassign⟩ :=
    selectedOriginalCellAssignment_history (S := fun _ : Unit => S (mach fixed.reference.2.1))
      (M := fun _ => M (mach fixed.reference.2.1)) () (M (mach fixed.reference.2.1)).tracked.initial
      hin term.1 (lowerCount + 1) ⟨by omega, by omega⟩
  refine ⟨entering, exiting, hhistory, fun value => ?_⟩
  have hradix : localBaseRadix fixed epsilon N fixed.reference.2.1 =
      q (mach fixed.reference.2.1) ^ dilTwoRadixExponent fixed epsilon N := by
    rw [dil_localBaseRadix_reference fixed epsilon N]
    unfold localRadix dilTwoRadixExponent
    rw [hbase fixed.reference.2.1]
  unfold dilCTable
  rw [dite_eq_left rfl, hassign, ite_eq_left rfl, hradix]
  exact comparisonCellFamily_centered (cmpUnitFrames F (mach fixed.reference.2.1)) (hq _) _ ()
    entering exiting value

/-! ## The `d`-readouts: ordinary cells at every label -/

/-- One boundary term of the `d`-readouts: an ordinary boundary array for every label. -/
abbrev DilDTerm :=
  (label : LocalLabel shape) →
    (M (mach label.2.1)).ReachableBoundaryAssignments (localUpperHeight fixed epsilon N label.2.1)

/-- The finite type of `d`-terms. -/
noncomputable instance instFintypeDilDTerm : Fintype (DilDTerm (M := M) fixed epsilon N mach) :=
  inferInstanceAs (Fintype ((label : LocalLabel shape) →
    (M (mach label.2.1)).ReachableBoundaryAssignments (localUpperHeight fixed epsilon N label.2.1)))

/-- The ordinary cell table of a `d`-term at a label and a height. -/
def dilDTable (term : DilDTerm (M := M) fixed epsilon N mach) (label : LocalLabel shape)
    (height : ℕ) : ℕ → ℂ :=
  comparisonCellFamily (cmpUnitFrames F (mach label.2.1)) (hq _)
    (localBaseRadix fixed epsilon N label.2.1)
    (ordinaryOriginalCellAssignment (S := fun _ : Unit => S (mach label.2.1)) ()
      (M (mach label.2.1)).tracked.initial (term label).val height)

/-- The terminal coefficient of a `d`-term, with static parities per label. -/
def dilDCoefficient (o : ∀ a, S a → ℂ) (kind : LocalLabel shape → ComparisonRowKind)
    (parity : LocalLabel shape → ℕ) (term : DilDTerm (M := M) fixed epsilon N mach) : ℂ :=
  ∏ label : LocalLabel shape, conjugatePow (parity label)
    ((F (mach label.2.1)).ordinaryComparisonBoundaryCoefficient (hq _) (cmpZero hq _)
      (cmpOutputMap (o _)) (cmpOutputTest (o _)) (kind label) (term label))

theorem norm_dilDCoefficient_le (o : ∀ a, S a → ℂ) (ho : ∀ a s, ‖o a s‖ ≤ 1)
    (kind : LocalLabel shape → ComparisonRowKind) (parity : LocalLabel shape → ℕ)
    (term : DilDTerm (M := M) fixed epsilon N mach) :
    ‖dilDCoefficient hq F fixed epsilon N mach o kind parity term‖ ≤ 1 := by
  rw [dilDCoefficient, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun label _ => by
    rw [norm_conjugatePow]
    exact (F (mach label.2.1)).norm_ordinaryComparisonBoundaryCoefficient_le_one (hq _)
      (cmpZero hq _) (cmpOutputMap (o _)) (cmpOutputTest (o _))
      (norm_cmpOutputTest_le _ (ho _)) (kind label) (term label))

theorem norm_dilDTable_le (term : DilDTerm (M := M) fixed epsilon N mach)
    (label : LocalLabel shape) (height value : ℕ) :
    ‖dilDTable hq F fixed epsilon N mach term label height value‖ ≤ 1 :=
  norm_comparisonCellTable_le_one _ _ _ _ _

/-- The number of `d`-terms is bounded independently of the scale once all window heights are. -/
theorem card_dilDTerm_le (cap : ℕ)
    (hcap : ∀ a, localUpperHeight fixed epsilon N a ≤ cap) :
    Fintype.card (DilDTerm (M := M) fixed epsilon N mach) ≤
      ((Finset.univ.sup fun c : Fin t =>
        Fintype.card (Automaton.ImageState (S := S c))) ^ cap) ^
          Fintype.card (LocalLabel shape) := by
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
  change Fintype.card ((label : LocalLabel shape) → _) ≤ (R ^ cap) ^ Fintype.card (LocalLabel shape)
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _label : LocalLabel shape, R ^ cap :=
      Finset.prod_le_prod fun label _ =>
        ((M (mach label.2.1)).card_reachableBoundaryAssignments_le _).trans (hpow _ _ (hcap _))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

/-- Paper: "All entries in the other group can be ordinary even for `C` by using its terminal
difference row": the exact ordinary boundary-state expansion of the product of all label rows
(rows of any kind, static parities), for real inputs with nonnegative floors inside the window
ranges. -/
theorem dil_d_rowProduct_eq_expansion (o : ∀ a, S a → ℂ)
    (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (hbase : ∀ a, shape.base a = q (mach a))
    (kind : LocalLabel shape → ComparisonRowKind) (parity : LocalLabel shape → ℕ)
    (y : LocalLabel shape → ℝ) (hy : ∀ label, 0 ≤ ⌊y label⌋)
    (hrange : ∀ label, ⌊y label⌋ <
      (localBaseRadix fixed epsilon N label.2.1 : ℤ) ^ localUpperHeight fixed epsilon N label.2.1) :
    (∏ label : LocalLabel shape, conjugatePow (parity label)
      (cmpRow hq F o (mach label.2.1) (kind label) ⌊y label⌋.toNat)) =
      ∑ term : DilDTerm (M := M) fixed epsilon N mach,
        dilDCoefficient hq F fixed epsilon N mach o kind parity term *
          ∏ label : LocalLabel shape,
            ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed epsilon N label.2.1),
              windowCellValue (localBaseRadix fixed epsilon N label.2.1)
                (dilDTable hq F fixed epsilon N mach term label height)
                (y label / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) := by
  let Qr := localBaseRadix fixed epsilon N
  let up := localUpperHeight fixed epsilon N
  let othCoeff := fun (label : LocalLabel shape)
      (index : (M (mach label.2.1)).ReachableBoundaryAssignments (up label.2.1)) =>
    conjugatePow (parity label)
      ((F (mach label.2.1)).ordinaryComparisonBoundaryCoefficient (hq _) (cmpZero hq _)
        (cmpOutputMap (o _)) (cmpOutputTest (o _)) (kind label) index)
  let othCells := fun (label : LocalLabel shape)
      (index : (M (mach label.2.1)).ReachableBoundaryAssignments (up label.2.1)) =>
    ∏ height ∈ Finset.Icc 1 (up label.2.1), windowCellValue (Qr label.2.1)
      (comparisonCellFamily (cmpUnitFrames F (mach label.2.1)) (hq _) (Qr label.2.1)
        (ordinaryOriginalCellAssignment (S := fun _ : Unit => S (mach label.2.1)) ()
          (M (mach label.2.1)).tracked.initial index.val height))
      (y label / (Qr label.2.1 : ℝ) ^ height)
  calc
    _ = ∏ label : LocalLabel shape, ∑ index, othCoeff label index * othCells label index := by
      apply Finset.prod_congr rfl
      intro label _
      have h := cmp_ordinary_expansion hq F o hzero (mach label.2.1) (kind label)
        (Qr label.2.1) (dilBaseExponent fixed epsilon N label.2.1) (up label.2.1)
        (dil_localBaseRadix_eq_exponent fixed epsilon N mach hbase label.2.1) (y label)
        (hy label) (hrange label)
      have hp := congrArg (conjugatePow (parity label)) h
      rw [conjugatePow_finite_sum] at hp
      simp_rw [conjugatePow_mul, conjugatePow_originalCellProduct] at hp
      exact hp
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro term _
      rw [Finset.prod_mul_distrib]
      rfl

/-- The exact ordinary expansion of the periodically extended row product at arbitrary real
inputs. -/
theorem dil_d_periodic_rowProduct_eq_expansion (o : ∀ a, S a → ℂ)
    (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (hbase : ∀ a, shape.base a = q (mach a))
    (kind : LocalLabel shape → ComparisonRowKind) (parity : LocalLabel shape → ℕ)
    (y : LocalLabel shape → ℝ) :
    (∏ label : LocalLabel shape, conjugatePow (parity label)
      (cmpRow hq F o (mach label.2.1) (kind label)
        (cmpPeriodicNat (localBaseRadix fixed epsilon N label.2.1)
          (localUpperHeight fixed epsilon N label.2.1) (y label)))) =
      ∑ term : DilDTerm (M := M) fixed epsilon N mach,
        dilDCoefficient hq F fixed epsilon N mach o kind parity term *
          ∏ label : LocalLabel shape,
            ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed epsilon N label.2.1),
              windowCellValue (localBaseRadix fixed epsilon N label.2.1)
                (dilDTable hq F fixed epsilon N mach term label height)
                (y label / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^ height) := by
  let Qr := localBaseRadix fixed epsilon N
  let up := localUpperHeight fixed epsilon N
  have hQ (a : Fin shape.baseCount) : 1 ≤ Qr a := by
    have h := dil_localBaseRadix_eq_exponent fixed epsilon N mach hbase a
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
  have hexp := dil_d_rowProduct_eq_expansion hq F fixed epsilon N mach o hzero hbase kind parity
    y' hy' hrange'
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

/-- Every `d`-table at a height inside the window range is an ordinary entry with a genuine image
history, at the radix exponent of its base. -/
theorem dilDTable_entry (hbase : ∀ a, shape.base a = q (mach a))
    (term : DilDTerm (M := M) fixed epsilon N mach) (label : LocalLabel shape) (height : ℕ)
    (hheight : 1 ≤ height ∧ height ≤ localUpperHeight fixed epsilon N label.2.1) :
    ∃ entering exiting : Automaton.ImageState (S := S (mach label.2.1)),
      (M (mach label.2.1)).HasImageHistory entering ∧
      ∀ value, dilDTable hq F fixed epsilon N mach term label height value =
        (F (mach label.2.1)).windowEntryTable (hq _) false 0 entering exiting
          (dilBaseExponent fixed epsilon N label.2.1) value := by
  have hin : (M (mach label.2.1)).HasImageHistory (M (mach label.2.1)).tracked.initial :=
    ⟨[], (M (mach label.2.1)).image_nil Finset.univ⟩
  obtain ⟨entering, exiting, hhistory, hassign⟩ :=
    ordinaryOriginalCellAssignment_history (S := fun _ : Unit => S (mach label.2.1))
      (M := fun _ => M (mach label.2.1)) () (M (mach label.2.1)).tracked.initial hin
      (term label) height hheight
  refine ⟨entering, exiting, hhistory, fun value => ?_⟩
  unfold dilDTable
  rw [hassign, dil_localBaseRadix_eq_exponent fixed epsilon N mach hbase label.2.1]
  exact comparisonCellFamily_ordinary (cmpUnitFrames F (mach label.2.1)) (hq _) _ ()
    entering exiting value

end GelfondSarnak.AutomaticOrbits
