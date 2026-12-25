import GelfondSarnak.Automata.SelectedBoundaryExpansion
import GelfondSarnak.Automata.ReachableBoundaryExpansion

/-!
# The selected centered expansion retains genuine image histories

Every discarded boundary assignment has zero weight. Restricting the
exact selected expansion to actual full-image histories therefore
preserves its value and coefficient budget. Every incoming window
image then has precisely the premise of the proved window theorem.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Actual full-image histories at every lower, selected and higher boundary. -/
def SelectedBoundaryHistory {lowerCount higherCount : ℕ}
    (index : ResetFrame.SelectedBoundaryIndex S lowerCount higherCount) : Prop :=
  (∀ h, M.HasImageHistory (index.1 h)) ∧ M.HasImageHistory index.2.1 ∧
    ∀ h, M.HasImageHistory (index.2.2 h)

/-- The actual finite selected-boundary index set used by the window theorem. -/
abbrev ReachableSelectedBoundaryAssignments (lowerCount higherCount : ℕ) :=
  {index : ResetFrame.SelectedBoundaryIndex S lowerCount higherCount //
    M.SelectedBoundaryHistory index}

/-- Paper: b:aut-comparison. Every original entering window
image in a retained selected-boundary term has a genuine full-image
history. The selected and every ordinary window are covered together. -/
theorem selectedBoundaryIncoming_histories {lowerCount higherCount : ℕ}
    (incoming : ImageState (S := S)) (hin : M.HasImageHistory incoming)
    (index : M.ReachableSelectedBoundaryAssignments lowerCount higherCount) :
    (∀ h : Fin lowerCount, M.HasImageHistory
      ((Fin.cons incoming index.val.1 : Fin (lowerCount + 1) → ImageState (S := S)) h.castSucc)) ∧
      M.HasImageHistory (ordinaryBoundaryExit incoming index.val.1) ∧
      ∀ h : Fin higherCount, M.HasImageHistory
        ((Fin.cons index.val.2.1 index.val.2.2 :
          Fin (higherCount + 1) → ImageState (S := S)) h.castSucc) := by
  refine ⟨?_, M.ordinaryBoundaryExit_image_history incoming hin index.val.1 index.property.1, ?_⟩
  · intro h
    exact M.ordinaryBoundaryIncoming_image_history incoming hin
      ⟨index.val.1, index.property.1⟩ h
  · intro h
    exact M.ordinaryBoundaryIncoming_image_history index.val.2.1 index.property.2.1
      ⟨index.val.2.2, index.property.2.2⟩ h

/-- Paper: b:aut-comparison. The exact history restriction
does not increase the original fixed selected-boundary index count. -/
theorem card_reachableSelectedBoundaryAssignments_le (lowerCount higherCount : ℕ) :
    Fintype.card (M.ReachableSelectedBoundaryAssignments lowerCount higherCount) ≤
      Fintype.card (ImageState (S := S)) ^ (lowerCount + 1 + higherCount) := by
  calc
    _ ≤ Fintype.card (ResetFrame.SelectedBoundaryIndex S lowerCount higherCount) :=
      Fintype.card_subtype_le _
    _ = _ := ResetFrame.card_selectedBoundaryIndex lowerCount higherCount

end Automaton

namespace ResetFrame

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:aut-comparison. Every nonzero selected-boundary
weight preserves the actual full-image histories through the lower,
selected centered and higher ordinary transitions. -/
theorem selectedBoundaryWeight_support {lowerCount higherCount : ℕ}
    (hq : 2 ≤ q) (incoming : Automaton.ImageState (S := S))
    (hin : M.HasImageHistory incoming)
    (lower : Fin lowerCount → List (Fin q)) (selected : List (Fin q))
    (higher : Fin higherCount → List (Fin q))
    (index : SelectedBoundaryIndex S lowerCount higherCount)
    (hweight : F.selectedBoundaryWeight hq incoming lower selected higher index ≠ 0) :
    M.SelectedBoundaryHistory index := by
  unfold selectedBoundaryWeight at hweight
  obtain ⟨hlowSelected, hhigher⟩ := mul_ne_zero_iff.mp hweight
  obtain ⟨hlower, hselected⟩ := mul_ne_zero_iff.mp hlowSelected
  have hlowHistory := M.ordinaryBoundaryWeight_support incoming hin lower index.1 hlower
  have hlowExit := M.ordinaryBoundaryExit_image_history incoming hin index.1 hlowHistory
  have hselectedHistory := F.centeredWindowEntry_outgoing_history hq
    (Automaton.ordinaryBoundaryExit incoming index.1) index.2.1 selected hlowExit hselected
  have hhighHistory := M.ordinaryBoundaryWeight_support index.2.1 hselectedHistory
    higher index.2.2 hhigher
  exact ⟨hlowHistory, hselectedHistory, hhighHistory⟩

/-- Paper: b:aut-comparison. The discarded selected-boundary
arrays have identically zero weight before any integration or averaging. -/
theorem selectedBoundaryWeight_eq_zero_of_unreachable {lowerCount higherCount : ℕ}
    (hq : 2 ≤ q) (incoming : Automaton.ImageState (S := S))
    (hin : M.HasImageHistory incoming)
    (lower : Fin lowerCount → List (Fin q)) (selected : List (Fin q))
    (higher : Fin higherCount → List (Fin q))
    (index : SelectedBoundaryIndex S lowerCount higherCount)
    (hunreachable : ¬ M.SelectedBoundaryHistory index) :
    F.selectedBoundaryWeight hq incoming lower selected higher index = 0 := by
  by_contra hweight
  exact hunreachable (F.selectedBoundaryWeight_support hq incoming hin lower selected higher index hweight)

/-- Paper: b:aut-comparison. The actual selected centered
expansion restricts exactly to finite boundary arrays whose images have
the genuine histories required by the window contraction theorem. -/
theorem comparisonBalancedRow_eq_reachable_selected_expansion {lowerCount higherCount : ℕ}
    (hq : 2 ≤ q) (zero : Fin q) (output : S → A) (test : A → ℂ)
    (hzero : ∀ s, output (M.step zero s) = output s)
    (incoming : Automaton.ImageState (S := S)) (hin : M.HasImageHistory incoming)
    (lower : Fin lowerCount → List (Fin q)) (selected : List (Fin q))
    (higher : Fin higherCount → List (Fin q)) :
    F.comparisonBalancedRow hq zero output test
        (M.tracked.run ((List.ofFn lower).flatten ++
          (selected ++ (List.ofFn higher).flatten)) incoming) =
      ∑ index : M.ReachableSelectedBoundaryAssignments lowerCount higherCount,
        F.selectedBoundaryWeight hq incoming lower selected higher index.val *
          F.selectedBoundaryCoefficient hq zero output test index.val := by
  have hrestrict := Finset.sum_congr_set
    {index : SelectedBoundaryIndex S lowerCount higherCount | M.SelectedBoundaryHistory index}
    (fun index => F.selectedBoundaryWeight hq incoming lower selected higher index *
      F.selectedBoundaryCoefficient hq zero output test index)
    (fun index => F.selectedBoundaryWeight hq incoming lower selected higher index.val *
      F.selectedBoundaryCoefficient hq zero output test index.val)
    (fun _ _ => rfl)
    (fun index hindex => by
      rw [F.selectedBoundaryWeight_eq_zero_of_unreachable hq incoming hin lower selected higher index hindex,
        zero_mul])
  exact (F.comparisonBalancedRow_eq_selected_expansion hq zero output test hzero
    incoming lower selected higher).trans hrestrict

/-- Paper: b:aut-comparison. The exact reachable selected
expansion keeps the scale-independent original coefficient budget. -/
theorem sum_norm_reachableSelectedBoundaryCoefficient_le {lowerCount higherCount : ℕ}
    (hq : 2 ≤ q) (zero : Fin q) (output : S → A) (test : A → ℂ)
    (htest : ∀ a, ‖test a‖ ≤ 1) :
    (∑ index : M.ReachableSelectedBoundaryAssignments lowerCount higherCount,
      ‖F.selectedBoundaryCoefficient hq zero output test index.val‖) ≤
      (Fintype.card (Automaton.ImageState (S := S)) : ℝ) ^
        (lowerCount + 1 + higherCount) := by
  calc
    _ ≤ ∑ _index : M.ReachableSelectedBoundaryAssignments lowerCount higherCount, (1 : ℝ) :=
      Finset.sum_le_sum fun index _ =>
        F.norm_selectedBoundaryCoefficient_le_one hq zero output test htest index.val
    _ = (Fintype.card (M.ReachableSelectedBoundaryAssignments lowerCount higherCount) : ℝ) := by
      simp
    _ ≤ _ := by
      exact_mod_cast M.card_reachableSelectedBoundaryAssignments_le lowerCount higherCount

end ResetFrame
end
end GelfondSarnak.Automata
