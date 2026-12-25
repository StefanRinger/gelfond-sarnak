import GelfondSarnak.Automata.TransitionGroup

/-!
# Actual control words for isolating the image kernel

The words are z 0 z w and d z z w. They have the same length and the
same outgoing image. Their actual transition quotient, divided by its
flat counterpart, is exactly the conjugated image ratio in the paper.
All cancellations preserve the order of the noncommutative factors.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace ResetFrame

noncomputable section

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

/-- The first actual upper control word, z 0 z w. -/
def imageControlLeft (zero : Fin q) (loop : List (Fin q)) : List (Fin q) :=
  ((F.word ++ [zero]) ++ F.word) ++ loop

/-- The second actual upper control word, d z z w. -/
def imageControlRight (d : Fin q) (loop : List (Fin q)) : List (Fin q) :=
  (([d] ++ F.word) ++ F.word) ++ loop

/-- Paper: b:finite-window. Each image-kernel comparison uses actual
control words of the same length. -/
theorem imageControl_lengths (zero d : Fin q) (loop : List (Fin q)) :
    (F.imageControlLeft zero loop).length = (F.imageControlRight d loop).length := by
  simp only [imageControlLeft, imageControlRight, List.length_append, List.length_singleton]
  omega

/-- Both actual upper control words finish at the reset image. -/
theorem imageControl_outgoing (zero d : Fin q) (loop : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage) (U : Image (M := M)) :
    F.act U (F.imageControlLeft zero loop) = F.baseImage ∧
      F.act U (F.imageControlRight d loop) = F.baseImage := by
  simp only [imageControlLeft, imageControlRight, F.act_append, F.act_reset, hloop, and_self]

/-- The first actual upper transition is sigma times the base zero digit. -/
theorem imageControlLeft_transition (zero : Fin q) (loop : List (Fin q))
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (U : Image (M := M)) :
    F.groupTransition U (F.imageControlLeft zero loop) =
      σ * F.groupTransition F.baseImage [zero] := by
  simp only [imageControlLeft, F.groupTransition_append, F.act_append, F.act_reset,
    F.groupTransition_reset, hσ, mul_one, one_mul]

/-- The second actual upper transition retains exactly the entering-image
digit transition, multiplied on the left by sigma. -/
theorem imageControlRight_transition (d : Fin q) (loop : List (Fin q))
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (U : Image (M := M)) :
    F.groupTransition U (F.imageControlRight d loop) = σ * F.groupTransition U [d] := by
  simp only [imageControlRight, F.groupTransition_append, F.act_append, F.act_reset,
    F.groupTransition_reset, hσ, mul_one, one_mul]

/-- The actual left quotient of the two padded upper word transitions. -/
def imageControlRatio (zero d : Fin q) (loop padding : List (Fin q))
    (U : Image (M := M)) : F.transitionGroup :=
  F.groupTransition U (F.imageControlRight d loop ++ padding) *
    (F.groupTransition U (F.imageControlLeft zero loop ++ padding))⁻¹

/-- Paper: b:finite-window. Common lower transitions cancel from the
actual left quotient, with no commutativity or image-independent lower
transition assumption. -/
theorem imageControlRatio_prefix (zero d : Fin q) (loop padding low : List (Fin q))
    (U : Image (M := M)) :
    F.groupTransition U (low ++ (F.imageControlRight d loop ++ padding)) *
      (F.groupTransition U (low ++ (F.imageControlLeft zero loop ++ padding)))⁻¹ =
        F.imageControlRatio zero d loop padding (F.act U low) := by
  simp [imageControlRatio, F.groupTransition_append, mul_assoc]

/-- Paper: b:finite-window. The actual padded upper quotient is the
claimed conjugated digit comparison, including the common high padding. -/
theorem imageControlRatio_eq (zero d : Fin q) (loop padding : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (U : Image (M := M)) :
    F.imageControlRatio zero d loop padding U =
      (F.groupTransition F.baseImage padding * σ) * F.groupTransition U [d] *
        (F.groupTransition F.baseImage [zero])⁻¹ *
          (F.groupTransition F.baseImage padding * σ)⁻¹ := by
  unfold imageControlRatio
  rw [F.groupTransition_append U (F.imageControlRight d loop) padding,
    F.groupTransition_append U (F.imageControlLeft zero loop) padding,
    (F.imageControl_outgoing zero d loop hloop U).1,
    (F.imageControl_outgoing zero d loop hloop U).2,
    F.imageControlLeft_transition zero loop σ hσ,
    F.imageControlRight_transition d loop σ hσ]
  simp only [mul_inv_rev, mul_assoc]

/-- Paper: b:aut-vertex-tuples. Dividing an actual control quotient
by the flat control quotient gives precisely b(U) times b(V) inverse.
This is the concrete word-level source of the vertex-comparison tuples. -/
theorem imageControlRatio_div_flat (zero d : Fin q) (loop padding : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage)
    (σ : F.transitionGroup) (hσ : F.groupTransition F.baseImage loop = σ)
    (U V : Image (M := M)) :
    F.imageControlRatio zero d loop padding U * (F.imageControlRatio zero d loop padding V)⁻¹ =
      ((F.groupTransition F.baseImage padding * σ) * F.groupTransition U [d] *
        (F.groupTransition F.baseImage padding * σ)⁻¹) *
      ((F.groupTransition F.baseImage padding * σ) * F.groupTransition V [d] *
        (F.groupTransition F.baseImage padding * σ)⁻¹)⁻¹ := by
  rw [F.imageControlRatio_eq zero d loop padding hloop σ hσ,
    F.imageControlRatio_eq zero d loop padding hloop σ hσ]
  simp [mul_assoc]

/-- Paper: b:finite-window. After arbitrary low inputs and the same
high padding, both controls have the same actual outgoing minimum image. -/
theorem imageControl_full_outgoing (zero d : Fin q) (loop padding low : List (Fin q))
    (hloop : F.act F.baseImage loop = F.baseImage) (U : Image (M := M)) :
    F.act U (low ++ (F.imageControlLeft zero loop ++ padding)) = F.act F.baseImage padding ∧
      F.act U (low ++ (F.imageControlRight d loop ++ padding)) = F.act F.baseImage padding := by
  simp only [F.act_append, (F.imageControl_outgoing zero d loop hloop (F.act U low)).1,
    (F.imageControl_outgoing zero d loop hloop (F.act U low)).2, and_self]

end
end ResetFrame
end GelfondSarnak.Automata
