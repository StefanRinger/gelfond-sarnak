import GelfondSarnak.Automata.Frames
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Existence of an idempotent minimum-rank reset word

The proof takes a nonempty minimum-rank word, restricts it to the
permutation of its image, and raises that permutation to its finite order.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

/-- Concatenate a word with itself the specified number of times. -/
def repeatWord {α : Type*} (w : List α) : ℕ → List α
  | 0 => []
  | n + 1 => repeatWord w n ++ w

@[simp] theorem repeatWord_zero {α : Type*} (w : List α) : repeatWord w 0 = [] := rfl

@[simp] theorem repeatWord_succ {α : Type*} (w : List α) (n : ℕ) :
    repeatWord w (n + 1) = repeatWord w n ++ w := rfl

@[simp] theorem repeatWord_length {α : Type*} (w : List α) (n : ℕ) :
    (repeatWord w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.succ_mul]

theorem repeatWord_ne_nil {α : Type*} {w : List α} (hw : w ≠ [])
    {n : ℕ} (hn : 0 < n) : repeatWord w n ≠ [] := by
  intro h
  have : (repeatWord w n).length = 0 := by rw [h]; rfl
  rw [repeatWord_length] at this
  exact (Nat.mul_pos hn (List.length_pos_iff.mpr hw)).ne' this

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Paper: b:aut-frames. A nonempty minimum-rank word exists whenever
the digit alphabet is nonempty. -/
theorem exists_nonempty_minimal_word (hq : 0 < q) :
    ∃ w : List (Fin q), w ≠ [] ∧ M.MinimalImage (M.image Finset.univ w) := by
  obtain ⟨U, hU⟩ := M.exists_minimalImage
  obtain ⟨v, hv⟩ := hU.1
  let d : Fin q := ⟨0, hq⟩
  refine ⟨v ++ [d], by simp, ?_⟩
  rw [M.image_append, hv]
  exact hU.image M [d]

/-- Paper: b:aut-frames. A minimum-rank word maps its own full-state
image onto itself. -/
theorem minimal_word_image_stable {w : List (Fin q)}
    (hw : M.MinimalImage (M.image Finset.univ w)) :
    M.image (M.image Finset.univ w) w = M.image Finset.univ w := by
  apply Finset.eq_of_subset_of_card_le
  · exact M.image_mono (Finset.subset_univ _) w
  · exact (hw.card_image M w).ge

/-- The permutation induced by a minimum-rank word on its image. -/
noncomputable def imagePermutation {w : List (Fin q)}
    (hw : M.MinimalImage (M.image Finset.univ w)) :
    Equiv.Perm (M.image Finset.univ w) := by
  let f : M.image Finset.univ w → M.image Finset.univ w := fun s =>
    ⟨M.run w s, M.run_mem_image w (Finset.mem_univ _)⟩
  have hf : Function.Injective f := by
    intro s t h
    exact Subtype.ext (hw.injOn M w s.property t.property (congrArg Subtype.val h))
  exact Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩

@[simp] theorem imagePermutation_apply_coe {w : List (Fin q)}
    (hw : M.MinimalImage (M.image Finset.univ w)) (s : M.image Finset.univ w) :
    ((M.imagePermutation hw s) : S) = M.run w s := rfl

theorem imagePermutation_pow_apply_coe {w : List (Fin q)}
    (hw : M.MinimalImage (M.image Finset.univ w))
    (n : ℕ) (s : M.image Finset.univ w) :
    (((M.imagePermutation hw) ^ n) s : S) = M.run (repeatWord w n) s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, M.imagePermutation_apply_coe, ih]
    rw [repeatWord_succ, M.run_append]

theorem image_repeatWord_succ {w : List (Fin q)}
    (hw : M.MinimalImage (M.image Finset.univ w)) (n : ℕ) :
    M.image Finset.univ (repeatWord w (n + 1)) = M.image Finset.univ w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [repeatWord_succ, M.image_append, ih, M.minimal_word_image_stable hw]

/-- Paper: b:aut-frames. The nonempty reset frame required by the
paper is constructed from the finite transition system, without an extra
assumption about the existence of an idempotent word. -/
theorem exists_resetFrame (hq : 0 < q) : Nonempty (ResetFrame M) := by
  classical
  obtain ⟨w, hwne, hw⟩ := M.exists_nonempty_minimal_word hq
  let p := M.imagePermutation hw
  have hp : 0 < orderOf p := orderOf_pos p
  have himage : M.image Finset.univ (repeatWord w (orderOf p)) =
      M.image Finset.univ w := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [hn]
    exact M.image_repeatWord_succ hw n
  refine ⟨{ base := M.image Finset.univ w
            minimal := hw
            word := repeatWord w (orderOf p)
            word_nonempty := repeatWord_ne_nil hwne hp
            image_eq := himage
            fixes := ?_ }⟩
  intro s hs
  have h := M.imagePermutation_pow_apply_coe hw (orderOf p) ⟨s, hs⟩
  rw [show (M.imagePermutation hw) ^ orderOf p = 1 from pow_orderOf_eq_one p] at h
  exact h.symm

/-- A fixed choice of the reset data; every choice satisfies the frame laws. -/
noncomputable def resetFrame (hq : 0 < q) : ResetFrame M :=
  Classical.choice (M.exists_resetFrame hq)

end Automaton
end GelfondSarnak.Automata
