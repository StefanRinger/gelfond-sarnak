import GelfondSarnak.Power.FinitePowerSublevelCells

/-!
# Actual positive and negative good intervals for finite power derivatives

The complement of a sublevel set is split by the original common root index
and the actual derivative sign. Every resulting piece is order-connected.
Both signs and all boundary conventions are explicit, so interval estimates
can be summed after paying the genuinely removed centers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set

namespace GelfondSarnak.PowerTransfer

/-- The strict good part of one original root cell in one actual sign. -/
def finitePowerGoodCell {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (k : ℕ) (left right level : ℝ) (index : FinitePowerSublevelIndex c amplitude k)
    (positive : Bool) : Set ℝ :=
  {x | x ∈ Icc left right ∧
    Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) x = index.val ∧
    if positive then level < finitePowerJet c amplitude 0 k x
      else finitePowerJet c amplitude 0 k x < -level}

/-- Paper: b:sp-analytic. The signed good pieces cover exactly
the strict complement of the actual sublevel set in the original interval. -/
theorem finitePowerGoodCell_union {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (k : ℕ) (left right level : ℝ) :
    (⋃ index : FinitePowerSublevelIndex c amplitude k, ⋃ positive : Bool,
      finitePowerGoodCell c amplitude k left right level index positive) =
        {x | x ∈ Icc left right ∧ level < |finitePowerJet c amplitude 0 k x|} := by
  ext x
  constructor
  · intro hx
    obtain ⟨index, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨positive, hx⟩ := Set.mem_iUnion.mp hx
    refine ⟨hx.1, ?_⟩
    cases positive with
    | false =>
        have hnegative : finitePowerJet c amplitude 0 k x < -level := by
          simpa only [Bool.false_eq_true, ite_false] using hx.2.2
        have habs := neg_le_abs (finitePowerJet c amplitude 0 k x)
        linarith
    | true =>
        have hpositive : level < finitePowerJet c amplitude 0 k x := by
          simpa only [ite_true] using hx.2.2
        exact hpositive.trans_le (le_abs_self _)
  · rintro ⟨hbox, hgood⟩
    let index : FinitePowerSublevelIndex c amplitude k :=
      ⟨Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) x,
        by
          have := Transfer.rootCellIndex_le (finitePowerRootCut c amplitude (k + 1)) x
          omega⟩
    apply Set.mem_iUnion.mpr
    refine ⟨index, ?_⟩
    by_cases hsign : 0 ≤ finitePowerJet c amplitude 0 k x
    · apply Set.mem_iUnion.mpr
      refine ⟨true, hbox, rfl, ?_⟩
      simpa only [ite_true, abs_of_nonneg hsign] using hgood
    · apply Set.mem_iUnion.mpr
      refine ⟨false, hbox, rfl, ?_⟩
      have hsign' : finitePowerJet c amplitude 0 k x ≤ 0 := (lt_of_not_ge hsign).le
      simp only [abs_of_nonpos hsign'] at hgood
      change finitePowerJet c amplitude 0 k x < -level
      linarith

/-- Paper: b:sp-analytic. The two actual signs in a root cell
are disjoint at every nonnegative level. Equality belongs to the bad set. -/
theorem finitePowerGoodCell_opposite_disjoint {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (left right : ℝ) {level : ℝ}
    (hlevel : 0 ≤ level) (index : FinitePowerSublevelIndex c amplitude k) :
    Disjoint (finitePowerGoodCell c amplitude k left right level index false)
      (finitePowerGoodCell c amplitude k left right level index true) := by
  rw [Set.disjoint_left]
  intro x hnegative hpositive
  have hn : finitePowerJet c amplitude 0 k x < -level := by
    simpa only [Bool.false_eq_true, ite_false] using hnegative.2.2
  have hp : level < finitePowerJet c amplitude 0 k x := by
    simpa only [ite_true] using hpositive.2.2
  linarith

/-- Paper: b:sp-analytic. Different original root indices give
disjoint good pieces independently of their selected signs. -/
theorem finitePowerGoodCell_index_disjoint {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (left right level : ℝ)
    {first second : FinitePowerSublevelIndex c amplitude k} (hne : first ≠ second)
    (firstSign secondSign : Bool) :
    Disjoint (finitePowerGoodCell c amplitude k left right level first firstSign)
      (finitePowerGoodCell c amplitude k left right level second secondSign) := by
  rw [Set.disjoint_left]
  intro x hfirst hsecond
  apply hne
  exact Fin.ext (hfirst.2.1.symm.trans hsecond.2.1)

/-- Paper: b:sp-analytic. Each actual signed good piece is an
interval in the order sense. Strict derivative bounds remain valid on
the whole interval between any two original good centers. -/
theorem finitePowerGoodCell_ordConnected {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) {left : ℝ} (hleft : 0 < left)
    (right level : ℝ) (index : FinitePowerSublevelIndex c amplitude k)
    (positive : Bool) :
    Set.OrdConnected (finitePowerGoodCell c amplitude k left right level index positive) := by
  constructor
  intro first hfirst last hlast middle hmiddle
  have hfirstLast : first ≤ last := hmiddle.1.trans hmiddle.2
  have hsame : Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) first =
      Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) last :=
    hfirst.2.1.trans hlast.2.1.symm
  have hroot (x : ℝ) (hx : x ∈ Icc first last) :
      Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) x =
        Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) first := by
    have hlow := Transfer.rootCellIndex_monotone (finitePowerRootCut c amplitude (k + 1)) hx.1
    have hhigh := Transfer.rootCellIndex_monotone (finitePowerRootCut c amplitude (k + 1)) hx.2
    omega
  refine ⟨⟨hfirst.1.1.trans hmiddle.1, hmiddle.2.trans hlast.1.2⟩,
    (hroot middle hmiddle).trans hfirst.2.1, ?_⟩
  have hmonotonicity := finitePowerJet_monotone_or_antitone_on_root_cell c amplitude 0 k
    (a := first) (b := last)
    (by simpa only [add_zero] using hleft.trans_le hfirst.1.1)
    (by simpa only [add_zero] using hroot)
  have hfirstMem : first ∈ Icc first last := ⟨le_rfl, hfirstLast⟩
  have hlastMem : last ∈ Icc first last := ⟨hfirstLast, le_rfl⟩
  cases positive with
  | false =>
      change finitePowerJet c amplitude 0 k middle < -level
      have hf : finitePowerJet c amplitude 0 k first < -level := by
        simpa only [Bool.false_eq_true, ite_false] using hfirst.2.2
      have hl : finitePowerJet c amplitude 0 k last < -level := by
        simpa only [Bool.false_eq_true, ite_false] using hlast.2.2
      rcases hmonotonicity with hmono | hanti
      · exact (hmono hmiddle hlastMem hmiddle.2).trans_lt hl
      · exact (hanti hfirstMem hmiddle hmiddle.1).trans_lt hf
  | true =>
      change level < finitePowerJet c amplitude 0 k middle
      have hf : level < finitePowerJet c amplitude 0 k first := by
        simpa only [ite_true] using hfirst.2.2
      have hl : level < finitePowerJet c amplitude 0 k last := by
        simpa only [ite_true] using hlast.2.2
      rcases hmonotonicity with hmono | hanti
      · exact hf.trans_le (hmono hfirstMem hmiddle hmiddle.1)
      · exact hl.trans_le (hanti hmiddle hlastMem hmiddle.2)

/-- Paper: b:sp-analytic. The original interval is the disjoint
bad/good split before any sum estimate or normalization is performed. -/
theorem finitePower_original_bad_good_split {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (left right level : ℝ) {x : ℝ}
    (hx : x ∈ Icc left right) :
    |finitePowerJet c amplitude 0 k x| ≤ level ∨
      ∃ index : FinitePowerSublevelIndex c amplitude k, ∃ positive : Bool,
        x ∈ finitePowerGoodCell c amplitude k left right level index positive := by
  by_cases hbad : |finitePowerJet c amplitude 0 k x| ≤ level
  · exact Or.inl hbad
  · right
    have hmem : x ∈ (⋃ index : FinitePowerSublevelIndex c amplitude k, ⋃ positive : Bool,
        finitePowerGoodCell c amplitude k left right level index positive) := by
      rw [finitePowerGoodCell_union]
      exact ⟨hx, lt_of_not_ge hbad⟩
    simpa only [Set.mem_iUnion] using hmem

end GelfondSarnak.PowerTransfer
