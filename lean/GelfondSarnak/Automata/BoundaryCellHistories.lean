import GelfondSarnak.Automata.FiniteBoundaryCells

/-!
# Actual image histories for the fixed-family boundary assignments

Every table at an original window height receives an entering pair with
an actual full-image word history. The selected table is centered exactly
at the original selected height. These are explicit algebraic facts about
the finite expansion indices, rather than assumptions on the cell family.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)}

/-- Paper: b:aut-comparison, window:substitution. Every
ordinary family assignment at an original height has an actual incoming
full-image history and is exactly its original ordinary entry. -/
theorem ordinaryOriginalCellAssignment_history (machine : Index)
    (incoming : Automaton.ImageState (S := S machine))
    (hin : (M machine).HasImageHistory incoming) {r : ℕ}
    (states : (M machine).ReachableBoundaryAssignments r)
    (height : ℕ) (hheight : 1 ≤ height ∧ height ≤ r) :
    ∃ entering exiting : Automaton.ImageState (S := S machine),
      (M machine).HasImageHistory entering ∧
        ordinaryOriginalCellAssignment machine incoming states.val height =
          comparisonCellIndex machine entering exiting .ordinary := by
  let h : Fin r := ⟨height - 1, by omega⟩
  refine ⟨(Fin.cons incoming states.val : Fin (r + 1) →
      Automaton.ImageState (S := S machine)) h.castSucc, states.val h,
    (M machine).ordinaryBoundaryIncoming_image_history incoming hin states h, ?_⟩
  have hval : h.val + 1 = height := by dsimp [h]; omega
  change originalHeightAssignment _ _ height = _
  rw [← hval]
  exact originalHeightAssignment_succ _ _ h

/-- Paper: b:aut-comparison, window:substitution. Every finite
selected assignment has an actual entering image history. Its only
centered kind is the original selected height. -/
theorem selectedBoundaryCellAssignment_history (machine : Index)
    (incoming : Automaton.ImageState (S := S machine))
    (hin : (M machine).HasImageHistory incoming) {lowerCount higherCount : ℕ}
    (index : (M machine).ReachableSelectedBoundaryAssignments lowerCount higherCount)
    (h : Fin (lowerCount + (higherCount + 1))) :
    ∃ entering exiting : Automaton.ImageState (S := S machine),
      (M machine).HasImageHistory entering ∧
        selectedBoundaryCellAssignment machine incoming index.val h =
          comparisonCellIndex machine entering exiting
            (if h.val = lowerCount then .centered else .ordinary) := by
  have histories := (M machine).selectedBoundaryIncoming_histories incoming hin index
  refine Fin.addCases (fun k => ?_) (fun k => ?_) h
  · refine ⟨(Fin.cons incoming index.val.1 : Fin (lowerCount + 1) →
        Automaton.ImageState (S := S machine)) k.castSucc,
      index.val.1 k, histories.1 k, ?_⟩
    rw [selectedBoundaryCellAssignment_lower]
    simp only [Fin.val_castAdd, ne_of_lt k.isLt, if_false]
    rfl
  · refine Fin.cases ?_ (fun k => ?_) k
    · refine ⟨Automaton.ordinaryBoundaryExit incoming index.val.1,
        index.val.2.1, histories.2.1, ?_⟩
      rw [selectedBoundaryCellAssignment_selected]
      simp only [Fin.val_natAdd, Fin.val_zero, Nat.add_zero, if_true]
    · refine ⟨(Fin.cons index.val.2.1 index.val.2.2 : Fin (higherCount + 1) →
          Automaton.ImageState (S := S machine)) k.castSucc,
        index.val.2.2 k, histories.2.2 k, ?_⟩
      rw [selectedBoundaryCellAssignment_higher]
      simp only [Fin.val_natAdd, Fin.val_succ,
        show lowerCount + (k.val + 1) ≠ lowerCount by omega, if_false]
      rfl

/-- Paper: b:aut-comparison, window:substitution. At every
original natural height the selected assignment carries an actual
entering image history; centering occurs exactly at the selected height. -/
theorem selectedOriginalCellAssignment_history (machine : Index)
    (incoming : Automaton.ImageState (S := S machine))
    (hin : (M machine).HasImageHistory incoming) {lowerCount higherCount : ℕ}
    (index : (M machine).ReachableSelectedBoundaryAssignments lowerCount higherCount)
    (height : ℕ) (hheight : 1 ≤ height ∧ height ≤ lowerCount + (higherCount + 1)) :
    ∃ entering exiting : Automaton.ImageState (S := S machine),
      (M machine).HasImageHistory entering ∧
        selectedOriginalCellAssignment machine incoming index.val height =
          comparisonCellIndex machine entering exiting
            (if height = lowerCount + 1 then .centered else .ordinary) := by
  let h : Fin (lowerCount + (higherCount + 1)) := ⟨height - 1, by omega⟩
  have hval : h.val + 1 = height := by dsimp [h]; omega
  obtain ⟨entering, exiting, hhistory, htable⟩ :=
    selectedBoundaryCellAssignment_history machine incoming hin index h
  refine ⟨entering, exiting, hhistory, ?_⟩
  have hindex : selectedOriginalCellAssignment machine incoming index.val height =
      selectedBoundaryCellAssignment machine incoming index.val h := by
    change originalHeightAssignment _ _ height = _
    rw [← hval]
    exact originalHeightAssignment_succ _ _ h
  rw [hindex]
  simpa only [show (h.val = lowerCount) ↔ height = lowerCount + 1 by omega] using htable

end
end GelfondSarnak.Automata
