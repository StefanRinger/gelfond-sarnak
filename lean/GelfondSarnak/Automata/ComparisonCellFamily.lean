import GelfondSarnak.Automata.OrdinaryEntryExpansion
import GelfondSarnak.Automata.RetainedWindowEntries

/-!
# The fixed finite cell family for automatic window substitution

The four kinds are the actual ordinary transition, its centered version,
the affine sign of an ordinary removable transition, and the constant
one. Every family index consists only of a machine, two tracked pairs
and one of those four kinds. The window length is read from the original
radix and is not part of the finite index set.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- The four literal kinds used in the exact original window expansion. -/
inductive ComparisonCellKind where
  | ordinary
  | centered
  | ordinarySign
  | constantOne
  deriving DecidableEq

instance : Fintype ComparisonCellKind :=
  ⟨{.ordinary, .centered, .ordinarySign, .constantOne}, by intro kind; cases kind <;> simp⟩

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))

/-- A cell-family index contains no scale, inner variable or window height. -/
abbrev ComparisonCellIndex (S : Index → Type*) [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] :=
  (j : Index) × Automaton.ImageState (S := S j) × Automaton.ImageState (S := S j) × ComparisonCellKind

/-- The actual cell value attached to a fixed machine and boundary pair. -/
def comparisonCellTable (hq : 2 ≤ q) (Q : ℕ) (index : ComparisonCellIndex S) (value : ℕ) : ℂ :=
  let ordinary := (frames index.1).windowEntryTable hq false 0 index.2.1 index.2.2.1 (Nat.log q Q) value
  match index.2.2.2 with
  | .ordinary => ordinary
  | .centered => (frames index.1).windowEntryTable hq true 0 index.2.1 index.2.2.1 (Nat.log q Q) value
  | .ordinarySign => ordinaryRemovalSign ordinary
  | .constantOne => 1

/-- The fixed finite family in the form used by the window-transfer theorem. -/
def comparisonCellFamily (hq : 2 ≤ q) :
    Targets.WindowCellFamily (Fintype.card (ComparisonCellIndex S)) :=
  fun Q index => comparisonCellTable frames hq Q ((Fintype.equivFin (ComparisonCellIndex S)).symm index)

/-- The fixed family index representing a literal machine/boundary/kind choice. -/
def comparisonCellIndex (machine : Index)
    (incoming outgoing : Automaton.ImageState (S := S machine)) (kind : ComparisonCellKind) :
    Fin (Fintype.card (ComparisonCellIndex S)) :=
  Fintype.equivFin (ComparisonCellIndex S) ⟨machine, incoming, outgoing, kind⟩

/-- Paper: b:aut-comparison. Every table in the common family
is unit bounded, including the signed removable ordinary entries. -/
theorem norm_comparisonCellTable_le_one (hq : 2 ≤ q) (Q : ℕ)
    (index : ComparisonCellIndex S) (value : ℕ) :
    ‖comparisonCellTable frames hq Q index value‖ ≤ 1 := by
  rcases index with ⟨machine, incoming, outgoing, kind⟩
  cases kind
  · exact (frames machine).norm_windowEntryTable_le_one hq false 0 incoming outgoing _ _
  · exact (frames machine).norm_windowEntryTable_le_one hq true 0 incoming outgoing _ _
  · have h := (M machine).norm_ordinaryWindowEntry_removalSign incoming outgoing
      (fixedLSDWord (by omega : 0 < q) (Nat.log q Q) value)
    simpa [comparisonCellTable, ResetFrame.windowEntryTable, conjugatePow] using h.le
  · simp [comparisonCellTable]

/-- Paper: b:aut-comparison, window:substitution. The actual fixed finite table family
satisfies the boundedness condition of the window-transfer theorem at every radix. -/
theorem comparisonCellFamily_bounded (hq : 2 ≤ q) :
    (comparisonCellFamily frames hq).Bounded := by
  intro Q index value _
  exact norm_comparisonCellTable_le_one frames hq Q _ value

/-- Paper: b:aut-comparison. Reading a fixed family index
recovers exactly its original machine and tracked boundary choices. -/
theorem comparisonCellFamily_index (hq : 2 ≤ q) (Q : ℕ) (machine : Index)
    (incoming outgoing : Automaton.ImageState (S := S machine))
    (kind : ComparisonCellKind) (value : ℕ) :
    comparisonCellFamily frames hq Q (comparisonCellIndex machine incoming outgoing kind) value =
      comparisonCellTable frames hq Q ⟨machine, incoming, outgoing, kind⟩ value := by
  simp only [comparisonCellFamily, comparisonCellIndex, Equiv.symm_apply_apply]

/-- Paper: b:aut-comparison. At the original power radix the
ordinary family member is exactly the literal original fixed-length entry. -/
theorem comparisonCellFamily_ordinary (hq : 2 ≤ q) (length : ℕ) (machine : Index)
    (incoming outgoing : Automaton.ImageState (S := S machine)) (value : ℕ) :
    comparisonCellFamily frames hq (q ^ length)
      (comparisonCellIndex machine incoming outgoing .ordinary) value =
      (frames machine).windowEntryTable hq false 0 incoming outgoing length value := by
  rw [comparisonCellFamily_index]
  simp only [comparisonCellTable, Nat.log_pow (by omega : 1 < q)]

/-- Paper: b:aut-comparison. At the original power radix the
centered family member is exactly one original centered entry. -/
theorem comparisonCellFamily_centered (hq : 2 ≤ q) (length : ℕ) (machine : Index)
    (incoming outgoing : Automaton.ImageState (S := S machine)) (value : ℕ) :
    comparisonCellFamily frames hq (q ^ length)
      (comparisonCellIndex machine incoming outgoing .centered) value =
      (frames machine).windowEntryTable hq true 0 incoming outgoing length value := by
  rw [comparisonCellFamily_index]
  simp only [comparisonCellTable, Nat.log_pow (by omega : 1 < q)]

/-- Paper: b:aut-comparison. Only the actual ordinary removable
entry is transformed into its affine sign at the same original cell. -/
theorem comparisonCellFamily_ordinarySign (hq : 2 ≤ q) (length : ℕ) (machine : Index)
    (incoming outgoing : Automaton.ImageState (S := S machine)) (value : ℕ) :
    comparisonCellFamily frames hq (q ^ length)
      (comparisonCellIndex machine incoming outgoing .ordinarySign) value =
      ordinaryRemovalSign ((frames machine).windowEntryTable hq false 0 incoming outgoing length value) := by
  rw [comparisonCellFamily_index]
  simp only [comparisonCellTable, Nat.log_pow (by omega : 1 < q)]

/-- Paper: b:aut-comparison. The other half of each removable
ordinary entry is the constant-one table at the same original label. -/
theorem comparisonCellFamily_constantOne (hq : 2 ≤ q) (Q : ℕ) (machine : Index)
    (incoming outgoing : Automaton.ImageState (S := S machine)) (value : ℕ) :
    comparisonCellFamily frames hq Q
      (comparisonCellIndex machine incoming outgoing .constantOne) value = 1 := by
  rw [comparisonCellFamily_index]
  rfl

end
end GelfondSarnak.Automata
