import GelfondSarnak.Automata.ComparisonFamilyExpansion

/-!
# The original retained-height witnesses of the full comparison expansion

Every original label at the actual selected height has one ordinary or
centered family table with a genuine incoming image history. The original
distinguished label is centered. These witnesses are extracted from the
actual finite boundary arrays used in the exact full-label expansion.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

variable {q : ℕ} {Index Label : Type*} [Fintype Index] [Fintype Label]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)}

/-- Paper: b:aut-comparison, window:substitution. The actual
full-label assignment satisfies the exact retained-entry witness field:
the incoming image has a true word history, the table has the indicated
ordinary/centered kind, and the original selected label is centered. -/
theorem comparisonFamilyAssignment_retained_history
    (machine : Label → Index) (selected : Label) {lowerCount higherCount : ℕ}
    (term : ComparisonFamilyTerm (M := M) machine selected lowerCount higherCount)
    (label : Label) :
    ∃ (incoming outgoing : Automaton.ImageState (S := S (machine label))) (centered : Bool),
      (M (machine label)).HasImageHistory incoming ∧
        comparisonFamilyAssignment machine selected term label (lowerCount + 1) =
          comparisonCellIndex (machine label) incoming outgoing
            (if centered then .centered else .ordinary) ∧
        (label = selected → centered = true) := by
  by_cases hlabel : label = selected
  · subst label
    have hin : (M (machine selected)).HasImageHistory (M (machine selected)).tracked.initial :=
      ⟨[], (M (machine selected)).image_nil Finset.univ⟩
    obtain ⟨incoming, outgoing, hhistory, htable⟩ :=
      selectedOriginalCellAssignment_history (machine selected) (M (machine selected)).tracked.initial
        hin term.1 (lowerCount + 1) ⟨by omega, by omega⟩
    refine ⟨incoming, outgoing, true, hhistory, ?_, fun _ => rfl⟩
    simpa [comparisonFamilyAssignment] using htable
  · have hin : (M (machine label)).HasImageHistory (M (machine label)).tracked.initial :=
      ⟨[], (M (machine label)).image_nil Finset.univ⟩
    obtain ⟨incoming, outgoing, hhistory, htable⟩ :=
      ordinaryOriginalCellAssignment_history (machine label) (M (machine label)).tracked.initial
        hin (term.2 ⟨label, hlabel⟩) (lowerCount + 1) ⟨by omega, by omega⟩
    refine ⟨incoming, outgoing, false, hhistory, ?_, ?_⟩
    · simpa [comparisonFamilyAssignment, hlabel] using htable
    · intro heq
      exact (hlabel heq).elim

end
end GelfondSarnak.Automata
