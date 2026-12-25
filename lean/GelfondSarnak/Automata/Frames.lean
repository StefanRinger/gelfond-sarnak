import GelfondSarnak.Automata.Algebra
import Mathlib.GroupTheory.Perm.Basic

/-!
# Reset frames and the transition cocycle

This file proves the algebraic identities for the actual restrictions of
the transition maps. Existence of the idempotent reset word is established
separately in `ResetWord.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- Paper: b:aut-frames. A nonempty minimum-rank word acting as the
identity on its image. This is finite automaton data, not an analytic input. -/
structure ResetFrame (M : Automaton q S) where
  base : Finset S
  minimal : M.MinimalImage base
  word : List (Fin q)
  word_nonempty : word ≠ []
  image_eq : M.image Finset.univ word = base
  fixes : ∀ s ∈ base, M.run word s = s

namespace ResetFrame

variable {M : Automaton q S} (F : ResetFrame M)

/-- The finite family of minimum-rank images. -/
abbrev Image := { U : Finset S // M.MinimalImage U }

/-- The distinguished minimum-rank image used as the model fibre. -/
def baseImage : Image (M := M) := ⟨F.base, F.minimal⟩

/-- The image action of a transition word. -/
def act (_F : ResetFrame M) (U : Image (M := M)) (w : List (Fin q)) : Image (M := M) :=
  ⟨M.image U.val w, U.property.image M w⟩

@[simp] theorem act_val (U : Image (M := M)) (w : List (Fin q)) :
    (F.act U w).val = M.image U.val w := rfl

@[simp] theorem act_nil (U : Image (M := M)) : F.act U [] = U := by
  apply Subtype.ext
  exact M.image_nil U.val

theorem act_append (U : Image (M := M)) (u v : List (Fin q)) :
    F.act U (u ++ v) = F.act (F.act U u) v := by
  apply Subtype.ext
  exact M.image_append U.val u v

/-- Paper: b:aut-frames. The reset word sends every minimum-rank image
onto the distinguished image. -/
theorem image_reset (U : Image (M := M)) : M.image U.val F.word = F.base := by
  apply Finset.eq_of_subset_of_card_le
  · rw [← F.image_eq]
    exact M.image_mono (Finset.subset_univ U.val) F.word
  · rw [U.property.card_image M F.word, U.property.card_eq M F.minimal]

@[simp] theorem act_reset (U : Image (M := M)) :
    F.act U F.word = F.baseImage := by
  apply Subtype.ext
  exact F.image_reset U

/-- Restriction of the reset map from a minimum-rank image to the model fibre. -/
def toBase (U : Image (M := M)) : U.val → F.base := fun s =>
  ⟨M.run F.word s, F.image_eq ▸ M.run_mem_image F.word (Finset.mem_univ _)⟩

@[simp] theorem toBase_apply_coe (U : Image (M := M)) (s : U.val) :
    ((F.toBase U s) : S) = M.run F.word s := rfl

theorem toBase_bijective (U : Image (M := M)) : Function.Bijective (F.toBase U) := by
  constructor
  · intro s t h
    exact Subtype.ext (U.property.injOn M F.word s.property t.property
      (congrArg Subtype.val h))
  · intro t
    have ht : (t : S) ∈ M.image U.val F.word := (F.image_reset U).symm ▸ t.property
    obtain ⟨s, hs, hst⟩ := M.mem_image_iff.mp ht
    exact ⟨⟨s, hs⟩, Subtype.ext hst⟩

/-- The reset restriction as an equivalence. -/
noncomputable def resetEquiv (U : Image (M := M)) : U.val ≃ F.base :=
  Equiv.ofBijective (F.toBase U) (F.toBase_bijective U)

/-- Paper: b:aut-frames. The frame is exactly the inverse of the reset
restriction, as in the paper. -/
noncomputable def frame (U : Image (M := M)) : F.base ≃ U.val :=
  (F.resetEquiv U).symm

@[simp] theorem frame_symm_apply_coe (U : Image (M := M)) (s : U.val) :
    (((F.frame U).symm s) : S) = M.run F.word s := rfl

@[simp] theorem run_reset_frame (U : Image (M := M)) (v : F.base) :
    M.run F.word (F.frame U v) = v :=
  congrArg Subtype.val ((F.resetEquiv U).apply_symm_apply v)

@[simp] theorem frame_reset (U : Image (M := M)) (s : U.val) :
    F.frame U (F.toBase U s) = s :=
  (F.resetEquiv U).symm_apply_apply s

@[simp] theorem frame_base : F.frame F.baseImage = Equiv.refl F.base := by
  apply Equiv.ext
  intro s
  apply (F.resetEquiv F.baseImage).injective
  change F.resetEquiv F.baseImage ((F.resetEquiv F.baseImage).symm s) =
    F.resetEquiv F.baseImage s
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (F.fixes s s.property).symm

/-- Paper: b:aut-frames. The transition permutation on the model fibre. -/
noncomputable def transition (U : Image (M := M)) (w : List (Fin q)) :
    Equiv.Perm F.base :=
  (F.frame U).trans ((M.imageEquiv U.property w).trans (F.resetEquiv (F.act U w)))

@[simp] theorem transition_apply_coe (U : Image (M := M)) (w : List (Fin q))
    (v : F.base) : ((F.transition U w v) : S) =
      M.run F.word (M.run w (F.frame U v)) := rfl

/-- Paper: b:aut-frames. Frames recover the actual state transition. -/
theorem frame_transition (U : Image (M := M)) (w : List (Fin q)) (v : F.base) :
    ((F.frame (F.act U w) (F.transition U w v)) : S) = M.run w (F.frame U v) := by
  exact congrArg Subtype.val ((F.resetEquiv (F.act U w)).symm_apply_apply
    (M.imageEquiv U.property w (F.frame U v)))

@[simp] theorem transition_nil (U : Image (M := M)) : F.transition U [] = 1 := by
  apply Equiv.ext
  intro v
  apply Subtype.ext
  simp

/-- Paper: b:aut-frames. The transition cocycle uses the transported
minimum-rank image in its second factor. -/
theorem transition_append (U : Image (M := M)) (u v : List (Fin q)) :
    F.transition U (u ++ v) = F.transition (F.act U u) v * F.transition U u := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  simp only [Equiv.Perm.mul_apply, F.transition_apply_coe, M.run_append]
  rw [F.frame_transition]

/-- Paper: b:aut-frames. The reset word has trivial transition in every
frame, rather than only at the distinguished image. -/
@[simp] theorem transition_reset (U : Image (M := M)) : F.transition U F.word = 1 := by
  apply Equiv.ext
  intro v
  apply Subtype.ext
  simp only [F.transition_apply_coe, F.run_reset_frame, Equiv.Perm.one_apply]
  exact F.fixes v v.property

end ResetFrame
end GelfondSarnak.Automata
