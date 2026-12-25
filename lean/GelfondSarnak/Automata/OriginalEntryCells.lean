import GelfondSarnak.Automata.EntryConfiguration
import GelfondSarnak.Automata.HaarCellBound

/-!
# Original cell averages and their actual tracked entry configurations

The distinguished machine is an arbitrary original index. Every other
machine remains in the complement subtype, with its original entry,
offset and carry. Conjugation is removed only after proving that the
actual transition and orbit-probability entries are real. No input word,
initial carry or boundary cell is discarded.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators

/-- Paper: b:finite-window. Separating the distinguished original
factor leaves exactly the other original indices, without duplication. -/
theorem prod_eq_selected_mul_prod_ne {Index : Type*} [Fintype Index]
    (selected : Index) (value : Index → ℂ) :
    (∏ j, value j) = value selected * ∏ j : {j : Index // j ≠ selected}, value j.val := by
  rw [← Finset.prod_subtype (Finset.univ.erase selected) (fun j => by simp) value]
  exact (Finset.mul_prod_erase Finset.univ value (Finset.mem_univ selected)).symm

/-- Paper: b:finite-window. The literal fixed-length word is
unchanged when its input is first reduced modulo the full window size. -/
theorem fixedLSDWord_mod_eq {q : ℕ} (hq : 0 < q) (length value : ℕ) :
    fixedLSDWord hq length (value % q ^ length) = fixedLSDWord hq length value :=
  fixedLSDWord_congr hq length _ _ (Nat.mod_mod _ _)

variable {q s : ℕ} {S : Fin s → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- The original incoming image/state pairs and arbitrary initial carries,
split at the distinguished original window index. -/
def windowEntryConfiguration {a : ℕ} (selected : Fin s)
    (incoming : ∀ j, Automaton.ImageState (S := S j)) (carry : CarryState a s) :
    (frames selected).EntryConfiguration
      (fun j : {j : Fin s // j ≠ selected} => frames j.val) a :=
  ((fun _vertex => incoming selected), (fun j _vertex => incoming j.val),
    carry selected, fun j => carry j.val)

/-- Paper: b:finite-window. The actual finite cell cube is exactly
the raw tracked entry cube, with an arbitrary distinguished centered
machine and every original foreign machine and initial carry retained. -/
theorem windowCellCube_eq_entryCube {a : ℕ} (hq : 2 ≤ q) (selected : Fin s)
    (centered : Fin s → Bool) (hcentered : centered selected = true)
    (parity : Fin s → ℕ) (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (length : ℕ) (offset : Fin s → Fin (q ^ length))
    (hoffset : (offset selected).val = 0) (carry : CarryState a s)
    (choice : CarryInput a (q ^ length)) :
    finiteCellCube (q ^ length)
      (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
        (incoming j) (outgoing j) length) choice offset carry =
      (frames selected).entryCube
        (fun j : {j : Fin s // j ≠ selected} => frames j.val) hq
        (fun j => centered j.val) length
        (windowEntryConfiguration frames selected incoming carry)
        (fun j => offset j.val) choice (outgoing selected) (fun j => outgoing j.val) := by
  simp only [finiteCellCube, Local.conjugatePow_prod,
    ResetFrame.windowEntryTable_eq_wordEntry, ResetFrame.conjugatePow_wordEntry,
    carryRemainder, fixedLSDWord_mod_eq]
  simp_rw [prod_eq_selected_mul_prod_ne selected]
  rw [Finset.prod_mul_distrib]
  simp only [ResetFrame.entryCube, windowEntryConfiguration, hcentered, hoffset]
  congr 1
  rw [Finset.prod_comm]
  apply Finset.prod_congr
  · ext j
    simp
  · intro j _
    apply Finset.prod_congr
    · ext vertex
      simp
    · intro vertex _
      rfl

/-- Paper: b:finite-window. The complete original finite carry
average is the actual raw entry average with exactly the same mass. -/
theorem windowCellAverage_eq_entryAverage {a : ℕ} (hq : 2 ≤ q) (selected : Fin s)
    (centered : Fin s → Bool) (hcentered : centered selected = true)
    (parity : Fin s → ℕ) (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (length : ℕ) (offset : Fin s → Fin (q ^ length))
    (hoffset : (offset selected).val = 0) (carry : CarryState a s) :
    finiteCellAverage (q ^ length)
      (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
        (incoming j) (outgoing j) length) offset carry =
      (frames selected).entryAverage
        (fun j : {j : Fin s // j ≠ selected} => frames j.val) hq
        (fun j => centered j.val) length
        (windowEntryConfiguration frames selected incoming carry)
        (fun j => offset j.val) (outgoing selected) (fun j => outgoing j.val) := by
  simp only [finiteCellAverage, ResetFrame.entryAverage, card_carryInput,
    windowCellCube_eq_entryCube frames hq selected centered hcentered parity
      incoming outgoing length offset hoffset carry]

/-- Paper: b:finite-window. A bound on the actual raw entry
averages gives the original circle or finite-grid window correlation.
Every incoming fractional carry remains universally quantified. -/
theorem haarWindowEntryCorrelation_le_of_entryBound
    {Group : Type*} [AddCommGroup Group] [MeasurableSpace Group]
    [MeasurableAdd Group] [MeasurableAdd₂ Group] {n : ℕ}
    (measure : Measure Group) [IsProbabilityMeasure measure] [IsAddLeftInvariant measure]
    (hq : 2 ≤ q) (selected : Fin s)
    (centered : Fin s → Bool) (hcentered : centered selected = true)
    (parity : Fin s → ℕ) (incoming outgoing : ∀ j, Automaton.ImageState (S := S j))
    (length : ℕ) (embedding : Group →+ UnitAddCircle) (hmeasurable : Measurable embedding)
    (offset : Fin s → ℝ) (hoffset : offset selected = 0)
    (shift : Fin (q ^ length) → Group)
    (hshift : ∀ u, embedding (shift u) =
      (((u.val : ℝ) / (q ^ length : ℕ) : ℝ) : UnitAddCircle))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hentry : ∀ carry : CarryState (n + 1) s,
      Real.sqrt ‖(frames selected).entryAverage
        (fun j : {j : Fin s // j ≠ selected} => frames j.val) hq
        (fun j => centered j.val) length
        (windowEntryConfiguration frames selected incoming carry)
        (fun j => windowOffsetResidues (pow_pos (by omega : 0 < q) length) offset j.val)
        (outgoing selected) (fun j => outgoing j.val)‖ ≤ bound) :
    functionWindowCorrelation measure
      (haarCellProduct embedding (q ^ length)
        (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
          (incoming j) (outgoing j) length) offset) n ≤ bound := by
  have hQ : 0 < q ^ length := pow_pos (by omega) length
  apply haarCellCorrelation_le_of_finiteBound measure hQ embedding hmeasurable
    (fun j => (frames j).windowEntryTable hq (centered j) (parity j)
      (incoming j) (outgoing j) length)
    (fun j k => (frames j).norm_windowEntryTable_le_one hq (centered j) (parity j)
      (incoming j) (outgoing j) length k) offset shift hshift bound hbound
  intro carry
  rw [windowCellAverage_eq_entryAverage frames hq selected centered hcentered parity
    incoming outgoing length (windowOffsetResidues hQ offset)
    (by simp [windowOffsetResidues, windowReadout, hoffset]) carry]
  exact hentry carry

end

end GelfondSarnak.Automata
