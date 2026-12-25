import GelfondSarnak.Automata.WordSegments
import GelfondSarnak.Automata.ResetWords
import Mathlib.Data.List.OfFn

/-!
# An actual reset occurrence forces minimum rank

The starting image may be any actual reachable image, not necessarily minimal. The property is not
claimed for arbitrary subsets. The counted finite-word avoidance predicate is tied to the exact
digit occurrence and then to the actual automaton image.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- The actual reset word, indexed by its exact finite positions. -/
def resetDigits : DigitBlock q F.word.length := F.word.get

@[simp] theorem ofFn_resetDigits : List.ofFn F.resetDigits = F.word := List.ofFn_get F.word

/-- Paper: b:finite-window. A reset occurrence forces minimum
rank after every actual prior history, whether its entering image was
already minimal or not. -/
theorem minimal_image_of_reset_occurrence (history low high : List (Fin q)) :
    M.MinimalImage
      (M.image (M.image Finset.univ history) (low ++ (F.word ++ high))) := by
  have hmin : M.MinimalImage (M.image Finset.univ F.word) := F.image_eq.symm ▸ F.minimal
  have heq : M.image (M.image Finset.univ history) (low ++ (F.word ++ high)) =
      M.image F.base high := by
    rw [← M.image_append, ← List.append_assoc, ← List.append_assoc,
      M.image_append Finset.univ ((history ++ low) ++ F.word) high,
      M.image_prefix_minimal_suffix (history ++ low) F.word hmin, F.image_eq]
  rw [heq]
  exact F.minimal.image M high

/-- A nonavoiding counted digit block contains the literal reset word
as an exact consecutive middle segment. -/
theorem reset_segment_of_not_avoids {L : ℕ} (w : DigitBlock q L)
    (hw : ¬ AvoidsReset F.resetDigits w) :
    ∃ low high : List (Fin q), List.ofFn w = low ++ (F.word ++ high) := by
  classical
  simp only [AvoidsReset, not_forall, not_not] at hw
  obtain ⟨start, hstart, hmatch⟩ := hw
  have hmiddle : ((List.ofFn w).drop start).take F.word.length = F.word := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro i hi hiw
      have hm := congrFun hmatch ⟨i, hiw⟩
      simpa only [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
        resetDigits, List.get_eq_getElem, Nat.add_comm] using hm
  refine ⟨(List.ofFn w).take start, (List.ofFn w).drop (start + F.word.length), ?_⟩
  have hdecomp := lsdWord_split_three (List.ofFn w) start F.word.length
  rw [hmiddle] at hdecomp
  exact hdecomp

/-- Paper: b:finite-window. Every nonavoiding counted block
forces minimum rank from every actual reachable entering image. -/
theorem minimal_image_of_not_avoidsReset {L : ℕ} (w : DigitBlock q L)
    (history : List (Fin q)) (hw : ¬ AvoidsReset F.resetDigits w) :
    M.MinimalImage (M.image (M.image Finset.univ history) (List.ofFn w)) := by
  obtain ⟨low, high, heq⟩ := F.reset_segment_of_not_avoids w hw
  rw [heq]
  exact F.minimal_image_of_reset_occurrence history low high

/-- Paper: b:finite-window. Failure to reach minimum rank is
contained in the already counted reset-avoidance event. -/
theorem nonminimal_image_avoidsReset {L : ℕ} (w : DigitBlock q L) (history : List (Fin q))
    (hbad : ¬ M.MinimalImage (M.image (M.image Finset.univ history) (List.ofFn w))) :
    AvoidsReset F.resetDigits w := by
  by_contra h
  exact hbad (F.minimal_image_of_not_avoidsReset w history h)

/-- Paper: b:finite-window. The counted failure bound applies to
actual failure to enter minimum rank from each fixed prior history. -/
theorem card_nonminimal_after_word_le (history : List (Fin q)) (m t : ℕ) :
    Fintype.card {w : DigitBlock q (m * F.word.length + t) //
      ¬ M.MinimalImage (M.image (M.image Finset.univ history) (List.ofFn w))} ≤
      (q ^ F.word.length - 1) ^ m * q ^ t := by
  classical
  calc
    _ ≤ Fintype.card {w : DigitBlock q (m * F.word.length + t) // AvoidsReset F.resetDigits w} :=
      Fintype.card_subtype_mono _ _ fun w hw => F.nonminimal_image_avoidsReset w history hw
    _ ≤ _ := card_avoidsReset_le F.resetDigits m t

/-- Paper: b:finite-window. The same bound is uniform over all
possible actual prior histories at once. Thus no conditioning on a
particular entering image is introduced when using the reset count. -/
theorem card_possible_nonminimal_le (m t : ℕ) :
    Fintype.card {w : DigitBlock q (m * F.word.length + t) //
      ∃ history : List (Fin q),
        ¬ M.MinimalImage (M.image (M.image Finset.univ history) (List.ofFn w))} ≤
      (q ^ F.word.length - 1) ^ m * q ^ t := by
  classical
  calc
    _ ≤ Fintype.card {w : DigitBlock q (m * F.word.length + t) // AvoidsReset F.resetDigits w} := by
      apply Fintype.card_subtype_mono
      intro w hw
      obtain ⟨history, hbad⟩ := hw
      exact F.nonminimal_image_avoidsReset w history hbad
    _ ≤ _ := card_avoidsReset_le F.resetDigits m t

end
end ResetFrame
end GelfondSarnak.Automata
