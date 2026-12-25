import GelfondSarnak.Automata.CenteredEntry
import GelfondSarnak.Automata.FixedLSDWords
import GelfondSarnak.Automata.CellCubes

/-!
# The actual ordinary and centered automaton cell tables

The table argument is decoded as the literal least-significant-first
window word of the prescribed length, with its high zero padding. The
ordinary and centered entries are the previously defined tracked-pair
entries of the actual machine.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- An actual window-entry table, allowing the prescribed conjugation. -/
def windowEntryTable (hq : 2 ≤ q) (centered : Bool) (parity : ℕ)
    (incoming outgoing : Automaton.ImageState (S := S)) (L n : ℕ) : ℂ :=
  conjugatePow parity
    (if centered then F.centeredWindowEntry hq incoming outgoing (fixedLSDWord (by omega) L n)
     else M.ordinaryWindowEntry incoming outgoing (fixedLSDWord (by omega) L n))

/-- Paper: b:aut-centred-entry, b:finite-window. All actual tables
satisfy the uniform unit bound, including centered and conjugated entries. -/
theorem norm_windowEntryTable_le_one (hq : 2 ≤ q) (centered : Bool) (parity : ℕ)
    (incoming outgoing : Automaton.ImageState (S := S)) (L n : ℕ) :
    ‖F.windowEntryTable hq centered parity incoming outgoing L n‖ ≤ 1 := by
  unfold windowEntryTable
  rw [Local.norm_conjugatePow]
  cases centered
  · exact M.norm_ordinaryWindowEntry_le_one incoming outgoing _
  · exact F.norm_centeredWindowEntry_le_one hq incoming outgoing _

/-- Paper: b:finite-window. The cell table retains the original
integer periodicity of the digit window. -/
theorem windowEntryTable_periodic (hq : 2 ≤ q) (centered : Bool) (parity : ℕ)
    (incoming outgoing : Automaton.ImageState (S := S)) (L : ℕ) :
    Function.Periodic (F.windowEntryTable hq centered parity incoming outgoing L) (q ^ L) := by
  intro n
  simp only [windowEntryTable, fixedLSDWord, Nat.add_mod_right]

end ResetFrame
end
end GelfondSarnak.Automata
