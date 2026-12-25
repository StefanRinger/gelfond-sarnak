import GelfondSarnak.Automata.ComparisonBoundaryExpansion

/-!
# Boundary expansions supported on actual full-image histories

The window estimate requires a word witnessing that every incoming image
is a full image. It does not require that every state in that image be
reachable from the automaton's initial state. This distinction permits
the actual centered kernel-orbit rows. The ordinary boundary expansion
restricts exactly to histories of images: every excluded weight is zero.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- A witness for the original full image, with no additional restriction
on the particular state belonging to that image. -/
def HasImageHistory (state : ImageState (S := S)) : Prop :=
  ∃ history : List (Fin q), M.image Finset.univ history = state.val.1

/-- The finite original boundary arrays whose image coordinates all
have genuine full-image histories. -/
abbrev ReachableBoundaryAssignments (r : ℕ) :=
  {states : Fin r → ImageState (S := S) // ∀ h, M.HasImageHistory (states h)}

/-- Paper: b:aut-comparison. Every ordinary continuation of an
actual full image retains a full-image word witness. -/
theorem hasImageHistory_tracked_run (incoming : ImageState (S := S))
    (hincoming : M.HasImageHistory incoming) (word : List (Fin q)) :
    M.HasImageHistory (M.tracked.run word incoming) := by
  rcases hincoming with ⟨history, hhistory⟩
  refine ⟨history ++ word, ?_⟩
  rw [M.image_append, hhistory]
  exact (congrArg Prod.fst (M.tracked_run word incoming)).symm

/-- Paper: b:aut-comparison. A nonzero original transition entry
forces its outgoing image to be the actual image reached from the input. -/
theorem hasImageHistory_of_ordinaryWindowEntry_ne_zero
    (incoming outgoing : ImageState (S := S)) (hincoming : M.HasImageHistory incoming)
    (word : List (Fin q)) (hentry : M.ordinaryWindowEntry incoming outgoing word ≠ 0) :
    M.HasImageHistory outgoing := by
  by_cases h : M.tracked.run word incoming = outgoing
  · rw [← h]
    exact M.hasImageHistory_tracked_run incoming hincoming word
  · rw [M.ordinaryWindowEntry_eq_indicator, if_neg h] at hentry
    exact (hentry rfl).elim

/-- Paper: b:aut-comparison. The actual final boundary has a
full-image witness whenever the input and all boundary images do. -/
theorem ordinaryBoundaryExit_image_history (incoming : ImageState (S := S))
    (hincoming : M.HasImageHistory incoming) {r : ℕ}
    (states : Fin r → ImageState (S := S))
    (hstates : ∀ h, M.HasImageHistory (states h)) :
    M.HasImageHistory (ordinaryBoundaryExit incoming states) := by
  have hall : ∀ h : Fin (r + 1),
      M.HasImageHistory ((Fin.cons incoming states : Fin (r + 1) → ImageState (S := S)) h) := by
    intro h
    refine Fin.cases ?_ (fun j => ?_) h
    · simpa only [Fin.cons_zero] using hincoming
    · simpa only [Fin.cons_succ] using hstates j
  exact hall (Fin.last r)

/-- Paper: b:aut-comparison. Every incoming window image in a
history-supported boundary assignment has exactly the witness required
by the original finite-state window contraction. -/
theorem ordinaryBoundaryIncoming_image_history (incoming : ImageState (S := S))
    (hincoming : M.HasImageHistory incoming) {r : ℕ}
    (states : M.ReachableBoundaryAssignments r) (h : Fin r) :
    M.HasImageHistory
      ((Fin.cons incoming states.val : Fin (r + 1) → ImageState (S := S)) h.castSucc) := by
  have hall : ∀ i : Fin (r + 1),
      M.HasImageHistory ((Fin.cons incoming states.val : Fin (r + 1) → ImageState (S := S)) i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hincoming
    · simpa only [Fin.cons_succ] using states.property j
  exact hall h.castSucc

/-- Paper: b:aut-comparison. Every nonzero ordinary boundary
weight is supported on actual full-image histories at every boundary. -/
theorem ordinaryBoundaryWeight_support (incoming : ImageState (S := S))
    (hincoming : M.HasImageHistory incoming) {r : ℕ}
    (words : Fin r → List (Fin q)) (states : Fin r → ImageState (S := S))
    (hweight : M.ordinaryBoundaryWeight incoming words states ≠ 0) :
    ∀ h, M.HasImageHistory (states h) := by
  induction r generalizing incoming with
  | zero => exact fun h => Fin.elim0 h
  | succ r ih =>
    have hrec := M.ordinaryBoundaryWeight_cons incoming (states 0) words (Fin.tail states)
    rw [Fin.cons_self_tail] at hrec
    rw [hrec] at hweight
    obtain ⟨hfirst, htail⟩ := mul_ne_zero_iff.mp hweight
    have hfirstHistory := M.hasImageHistory_of_ordinaryWindowEntry_ne_zero
      incoming (states 0) hincoming (words 0) hfirst
    have htailHistory := ih (states 0) hfirstHistory (Fin.tail words) (Fin.tail states) htail
    intro h
    exact Fin.cases hfirstHistory (fun j => htailHistory j) h

/-- Paper: b:aut-comparison. Every boundary array without the
required original image histories has identically zero ordinary weight. -/
theorem ordinaryBoundaryWeight_eq_zero_of_unreachable (incoming : ImageState (S := S))
    (hincoming : M.HasImageHistory incoming) {r : ℕ}
    (words : Fin r → List (Fin q)) (states : Fin r → ImageState (S := S))
    (hunreachable : ¬ ∀ h, M.HasImageHistory (states h)) :
    M.ordinaryBoundaryWeight incoming words states = 0 := by
  by_contra hweight
  exact hunreachable (M.ordinaryBoundaryWeight_support incoming hincoming words states hweight)

/-- Paper: b:aut-comparison. The exact complete boundary
expansion can be restricted to the finite family of actual full-image
histories, so every retained window satisfies the original input premise. -/
theorem sum_reachableBoundaryWeight_mul (incoming : ImageState (S := S))
    (hincoming : M.HasImageHistory incoming) {r : ℕ}
    (words : Fin r → List (Fin q)) (row : ImageState (S := S) → ℂ) :
    (∑ states : M.ReachableBoundaryAssignments r,
      M.ordinaryBoundaryWeight incoming words states.val *
        row (ordinaryBoundaryExit incoming states.val)) =
      row (M.tracked.run (List.ofFn words).flatten incoming) := by
  have hrestrict := Finset.sum_congr_set
    {states : Fin r → ImageState (S := S) | ∀ h, M.HasImageHistory (states h)}
    (fun states => M.ordinaryBoundaryWeight incoming words states *
      row (ordinaryBoundaryExit incoming states))
    (fun states => M.ordinaryBoundaryWeight incoming words states.val *
      row (ordinaryBoundaryExit incoming states.val))
    (fun _ _ => rfl)
    (fun states hstates => by
      rw [M.ordinaryBoundaryWeight_eq_zero_of_unreachable incoming hincoming words states hstates,
        zero_mul])
  exact hrestrict.symm.trans (M.sum_ordinaryBoundaryWeight_mul incoming words row)

/-- Paper: b:aut-comparison. Restricting to actual image
histories does not enlarge the original fixed boundary-index budget. -/
theorem card_reachableBoundaryAssignments_le (r : ℕ) :
    Fintype.card (M.ReachableBoundaryAssignments r) ≤
      Fintype.card (ImageState (S := S)) ^ r := by
  calc
    _ ≤ Fintype.card (Fin r → ImageState (S := S)) := Fintype.card_subtype_le _
    _ = _ := by simp

end Automaton
end
end GelfondSarnak.Automata
