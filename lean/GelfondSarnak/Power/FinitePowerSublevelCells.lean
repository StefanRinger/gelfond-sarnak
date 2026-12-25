import GelfondSarnak.Power.FinitePowerCombination

/-!
# Actual interval cells of a finite-power sublevel set

The common root cut comes from the true derivative polynomials. On every
positive root cell the original derivative is monotone in one direction.
Its sublevel set therefore remains order-connected. These cells partition
the original sublevel set, with a bound fixed before all coefficients and
thresholds. No exceptional-set mass is normalized away here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Set

namespace GelfondSarnak.PowerTransfer

/-- The original root cells, including singleton roots, for the derivative
of order `k` and its next derivative. -/
abbrev FinitePowerSublevelIndex {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (k : ℕ) :=
  Fin (2 * (finitePowerRootCut c amplitude (k + 1)).card + 1)

/-- The actual sublevel subset of one original positive root cell. -/
def finitePowerSublevelCell {s : ℕ} (c : ℝ) (amplitude : Fin s → ℝ)
    (k : ℕ) (left right level : ℝ) (index : FinitePowerSublevelIndex c amplitude k) :
    Set ℝ :=
  {x | x ∈ Icc left right ∧
    Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) x = index.val ∧
    |finitePowerJet c amplitude 0 k x| ≤ level}

/-- Paper: b:sp-analytic. The entire number of candidate
sublevel cells is bounded before all coefficients, scales and levels. -/
theorem finitePowerSublevelIndex_card_le {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) :
    Fintype.card (FinitePowerSublevelIndex c amplitude k) ≤
      2 * ((k + 2) * (s - 1)) + 1 := by
  rw [Fintype.card_fin]
  have hcard : (finitePowerRootCut c amplitude (k + 1)).card ≤ (k + 2) * (s - 1) := by
    simpa only [Nat.add_assoc] using finitePowerRootCut_card_le c amplitude (k + 1)
  omega

/-- Paper: b:sp-analytic. The cells contain exactly the original
sublevel set, including all endpoints and roots. -/
theorem finitePowerSublevelCell_union {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (left right level : ℝ) :
    (⋃ index : FinitePowerSublevelIndex c amplitude k,
      finitePowerSublevelCell c amplitude k left right level index) =
        {x | x ∈ Icc left right ∧ |finitePowerJet c amplitude 0 k x| ≤ level} := by
  ext x
  constructor
  · intro hx
    obtain ⟨index, hx⟩ := Set.mem_iUnion.mp hx
    exact ⟨hx.1, hx.2.2⟩
  · intro hx
    let index : FinitePowerSublevelIndex c amplitude k :=
      ⟨Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) x,
        by
          have := Transfer.rootCellIndex_le
            (finitePowerRootCut c amplitude (k + 1)) x
          omega⟩
    exact Set.mem_iUnion.mpr ⟨index, hx.1, rfl, hx.2⟩

/-- Paper: b:sp-analytic. Different original root cells contribute
disjoint sublevel pieces; their later lengths are not double-counted. -/
theorem finitePowerSublevelCell_disjoint {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) (left right level : ℝ)
    {first second : FinitePowerSublevelIndex c amplitude k} (hne : first ≠ second) :
    Disjoint (finitePowerSublevelCell c amplitude k left right level first)
      (finitePowerSublevelCell c amplitude k left right level second) := by
  rw [Set.disjoint_left]
  intro x hfirst hsecond
  apply hne
  apply Fin.ext
  exact hfirst.2.1.symm.trans hsecond.2.1

private theorem rootCellIndex_between (cut : Finset ℝ) {first last middle : ℝ}
    (hmiddle : middle ∈ Icc first last)
    (hcell : Transfer.rootCellIndex cut first = Transfer.rootCellIndex cut last) :
    Transfer.rootCellIndex cut middle = Transfer.rootCellIndex cut first := by
  have hleft := Transfer.rootCellIndex_monotone cut hmiddle.1
  have hright := Transfer.rootCellIndex_monotone cut hmiddle.2
  omega

/-- Paper: b:sp-analytic. Every actual sublevel piece is an
interval in the order sense. The proof uses the sign of the genuine next
derivative on the common root cell, not an assumed component decomposition. -/
theorem finitePowerSublevelCell_ordConnected {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) {left : ℝ} (hleft : 0 < left)
    (right level : ℝ) (index : FinitePowerSublevelIndex c amplitude k) :
    Set.OrdConnected (finitePowerSublevelCell c amplitude k left right level index) := by
  constructor
  intro first hfirst last hlast middle hmiddle
  have hfirstLast : first ≤ last := hmiddle.1.trans hmiddle.2
  have hfirstPositive : 0 < first := hleft.trans_le hfirst.1.1
  have hsame : Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) first =
      Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) last :=
    hfirst.2.1.trans hlast.2.1.symm
  have hindex : Transfer.rootCellIndex (finitePowerRootCut c amplitude (k + 1)) middle =
      index.val := (rootCellIndex_between _ hmiddle hsame).trans hfirst.2.1
  refine ⟨⟨hfirst.1.1.trans hmiddle.1, hmiddle.2.trans hlast.1.2⟩, hindex, ?_⟩
  have hmono := finitePowerJet_monotone_or_antitone_on_root_cell c amplitude 0 k
    (a := first) (b := last) (by simpa only [add_zero] using hfirstPositive)
    (by
      intro x hx
      simpa only [add_zero] using rootCellIndex_between _ hx hsame)
  have hfirstMem : first ∈ Icc first last := ⟨le_rfl, hfirstLast⟩
  have hlastMem : last ∈ Icc first last := ⟨hfirstLast, le_rfl⟩
  rcases hmono with hmono | hanti
  · exact abs_le.mpr
      ⟨(abs_le.mp hfirst.2.2).1.trans (hmono hfirstMem hmiddle hmiddle.1),
        (hmono hmiddle hlastMem hmiddle.2).trans (abs_le.mp hlast.2.2).2⟩
  · exact abs_le.mpr
      ⟨(abs_le.mp hlast.2.2).1.trans (hanti hmiddle hlastMem hmiddle.2),
        (hanti hfirstMem hmiddle hmiddle.1).trans (abs_le.mp hfirst.2.2).2⟩

/-- Paper: b:sp-analytic. Any two points in the same sublevel
piece supply a genuine whole interval on which the bound holds. This is
the interval passed to the quantitative interpolation estimate. -/
theorem finitePowerSublevelCell_interval_bound {s : ℕ} (c : ℝ)
    (amplitude : Fin s → ℝ) (k : ℕ) {left : ℝ} (hleft : 0 < left)
    (right level : ℝ) (index : FinitePowerSublevelIndex c amplitude k)
    {first last : ℝ}
    (hfirst : first ∈ finitePowerSublevelCell c amplitude k left right level index)
    (hlast : last ∈ finitePowerSublevelCell c amplitude k left right level index) :
    ∀ x ∈ Icc first last, |finitePowerJet c amplitude 0 k x| ≤ level := by
  intro x hx
  exact ((finitePowerSublevelCell_ordConnected c amplitude k hleft right level index).out
    hfirst hlast hx).2.2

end GelfondSarnak.PowerTransfer
