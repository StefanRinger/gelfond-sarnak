import GelfondSarnak.Automata.OutputLaw
import GelfondSarnak.Automata.PrimitiveReachability
import Mathlib.Data.Fintype.Powerset

/-!
# Actual least-significant-digit outputs

This file connects the word construction with natural inputs and an
explicit finite-state presentation of the structured probability law.
Reachability is used to derive statewise zero invariance from the paper's
output-padding convention at the initial state.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

/-- Canonical least-significant-first digits, with the empty word at zero. -/
def lsdDigits {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : List (Fin q) :=
  if hn : n = 0 then []
  else ⟨n % q, Nat.mod_lt _ (by omega)⟩ :: lsdDigits hq (n / q)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)

@[simp] theorem lsdDigits_zero {q : ℕ} (hq : 2 ≤ q) : lsdDigits hq 0 = [] := by
  rw [lsdDigits]
  simp

/-- The canonical digit list has the ordinary natural-number value. -/
theorem lsdDigits_value {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    Nat.ofDigits q ((lsdDigits hq n).map Fin.val) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    · rw [lsdDigits, dif_neg hn, List.map_cons, Nat.ofDigits_cons,
        ih (n / q) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))]
      exact Nat.mod_add_div n q

namespace Automaton

variable {q : ℕ} {S A : Type*} (M : Automaton q S)

/-- The actual least-significant-digit output on a natural input. -/
def lsdOutput (hq : 2 ≤ q) (o : S → A) (n : ℕ) : A :=
  o (M.run (lsdDigits hq n) M.initial)

/-- Paper: b:aut-law. Padding invariance at the initial state,
together with reachability, gives exactly the statewise zero invariance
used to transport the structured law. -/
theorem output_zero_invariant_of_reachable (zero : Fin q) (o : S → A)
    (hreach : ∀ s : S, M.Reachable s)
    (hpadding : ∀ w : List (Fin q),
      o (M.run (w ++ [zero]) M.initial) = o (M.run w M.initial)) :
    ∀ s : S, o (M.step zero s) = o s := by
  intro s
  obtain ⟨w, hw⟩ := hreach s
  simpa only [M.run_append, M.run_singleton, hw] using hpadding w

variable [Fintype S] [DecidableEq S]

/-- The finite tracked image/state set, with the actual membership invariant. -/
abbrev ImageState := {x : Finset S × S // x.2 ∈ x.1}

/-- Paper: b:aut-law. The tracked image/state set is finite. -/
theorem tracked_state_finite : Finite (ImageState (S := S)) := inferInstance

/-- Paper: b:aut-law. The explicit finite-state tracker for the
image/state pair used by the output-law construction. -/
def tracked : Automaton q (ImageState (S := S)) where
  initial := ⟨(Finset.univ, M.initial), Finset.mem_univ _⟩
  step d x := ⟨(M.image x.val.1 [d], M.step d x.val.2),
    M.run_mem_image [d] x.property⟩

theorem tracked_run (w : List (Fin q)) (x : ImageState (S := S)) :
    (M.tracked.run w x).val = (M.image x.val.1 w, M.run w x.val.2) := by
  induction w generalizing x with
  | nil => simp [tracked]
  | cons d w ih =>
    rw [M.tracked.run_cons, ih]
    apply Prod.ext
    · exact (M.image_append x.val.1 [d] w).symm
    · rfl

end Automaton

namespace ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
variable {M : Automaton q S} (F : ResetFrame M)

/-- The output law evaluated directly on a tracked finite state. -/
def stateLaw (hq : 2 ≤ q) (o : S → A) (x : Automaton.ImageState (S := S)) : OutputLaw A :=
  if h : M.MinimalImage x.val.1 then
    F.framedLaw hq ⟨x.val.1, h⟩ o ⟨x.val.2, x.property⟩
  else OutputLaw.pointMass (o x.val.2)

/-- The finite-state output includes the prescribed fixed high-zero suffix. -/
def paddedStateLaw (hq : 2 ≤ q) (zero : Fin q) (o : S → A)
    (x : Automaton.ImageState (S := S)) : OutputLaw A :=
  F.stateLaw hq o (M.tracked.run (List.replicate (Fintype.card S) zero) x)

theorem stateLaw_tracked_run (hq : 2 ≤ q) (o : S → A) (w : List (Fin q)) :
    F.stateLaw hq o (M.tracked.run w M.tracked.initial) = F.wordLaw hq o w := by
  have htrack : M.tracked.run w M.tracked.initial =
      (⟨(M.image Finset.univ w, M.run w M.initial),
        M.run_mem_image w (Finset.mem_univ _)⟩ : Automaton.ImageState (S := S)) := by
    apply Subtype.ext
    exact M.tracked_run w M.tracked.initial
  rw [htrack]
  rfl

/-- Paper: b:aut-law. The entire structured probability law is an
explicit finite-state output on the actual least-significant-digit input. -/
theorem structured_law_is_finite_state (hq : 2 ≤ q) (zero : Fin q) (o : S → A)
    (n : ℕ) :
    M.tracked.lsdOutput hq (F.paddedStateLaw hq zero o) n =
      F.paddedWordLaw hq zero o (lsdDigits hq n) := by
  unfold Automaton.lsdOutput paddedStateLaw paddedWordLaw
  rw [← M.tracked.run_append, F.stateLaw_tracked_run]

/-- Paper: b:aut-decomposition. The explicit structured and
balanced values recover the original automatic value at every input. -/
theorem natural_output_decomposition (hq : 2 ≤ q) (zero : Fin q)
    (o : S → ℂ) (n : ℕ) :
    M.lsdOutput hq o n =
      F.paddedWordMean hq zero o (lsdDigits hq n) +
        (M.lsdOutput hq o n - F.paddedWordMean hq zero o (lsdDigits hq n)) := by
  rw [← add_sub_assoc, add_sub_cancel_left]

end
end ResetFrame
end GelfondSarnak.Automata
