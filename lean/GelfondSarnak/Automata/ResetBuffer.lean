import GelfondSarnak.Automata.CylinderSuffix
import GelfondSarnak.Automata.CarryQuotient

/-!
# Cancellation behind a common actual minimal buffer

The protected middle word forces one incoming image for the upper
comparison. The protected high word forces one outgoing image. The
left quotient is consequently independent of every lower input.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window. A genuine minimum-image buffer forces
the same image after every lower input and every minimal entering image. -/
theorem act_common_buffer (U V : Image (M := M))
    (low buffer : List (Fin q)) (hbuffer : M.image Finset.univ buffer = V.val) :
    F.act U (low ++ buffer) = V := by
  rw [F.act_append]
  apply Subtype.ext
  change M.image (F.act U low).val buffer = V.val
  rw [M.minimal_image_of_minimal_word (F.act U low).val (F.act U low).property buffer
    (hbuffer.symm ▸ V.property), hbuffer]

/-- Paper: b:finite-window. Behind a fixed actual minimal buffer,
the left quotient cancels every lower transition in its exact order. -/
theorem leftQuotient_common_buffer (U V : Image (M := M))
    (low buffer left right : List (Fin q))
    (hbuffer : M.image Finset.univ buffer = V.val) :
    F.groupTransition U ((low ++ buffer) ++ right) *
      (F.groupTransition U ((low ++ buffer) ++ left))⁻¹ =
        F.groupTransition V right * (F.groupTransition V left)⁻¹ := by
  rw [F.groupTransition_append U (low ++ buffer) right,
    F.groupTransition_append U (low ++ buffer) left,
    F.act_common_buffer U V low buffer hbuffer]
  simp [mul_assoc]

/-- Paper: b:finite-window. Dividing by the flat comparison removes
the entire foreign-offset component; the two lower words and entering
images may differ arbitrarily. -/
theorem foreign_offset_flat_cancellation (U Uflat V : Image (M := M))
    (low flat buffer left right : List (Fin q))
    (hbuffer : M.image Finset.univ buffer = V.val) :
    (F.groupTransition U ((low ++ buffer) ++ right) *
      (F.groupTransition U ((low ++ buffer) ++ left))⁻¹) *
      (F.groupTransition Uflat ((flat ++ buffer) ++ right) *
        (F.groupTransition Uflat ((flat ++ buffer) ++ left))⁻¹)⁻¹ = 1 := by
  rw [F.leftQuotient_common_buffer U V low buffer left right hbuffer,
    F.leftQuotient_common_buffer Uflat V flat buffer left right hbuffer,
    mul_inv_cancel]

/-- Paper: b:finite-window. A genuine common minimal high word
fixes the complete outgoing image for every lower/control input. -/
theorem common_high_word_outgoing (U W : Image (M := M))
    (low buffer control high : List (Fin q))
    (hhigh : M.image Finset.univ high = W.val) :
    F.act U (((low ++ buffer) ++ control) ++ high) = W :=
  F.act_common_buffer U W ((low ++ buffer) ++ control) high hhigh

end
end GelfondSarnak.Automata.ResetFrame
