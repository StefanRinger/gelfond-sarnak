import GelfondSarnak.Automata.CarryQuotient
import GelfondSarnak.Automata.OrbitAverage

/-!
# Structured outputs on minimum-rank images

The scalar average is the integral of the output against the exact finite
orbit law from `b:aut-law`. Applying the construction to indicator outputs
recovers every coordinate of that law.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata
namespace ResetFrame

noncomputable section
open Classical

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Automaton q S} (F : ResetFrame M)

@[simp] theorem groupTransition_smul (U : Image (M := M)) (w : List (Fin q)) (v : F.base) :
    F.groupTransition U w • v = F.transition U w v := rfl

/-- Paper: b:aut-law. Integration of an output against the actual
uniform carry-kernel orbit in a minimum-rank image. -/
def framedAverage (hq : 2 ≤ q) (U : Image (M := M)) (o : S → ℂ) (s : U.val) : ℂ :=
  orbitAverage (F.carryKernel hq) (fun v : F.base => o (F.frame U v)) ((F.frame U).symm s)

/-- Paper: b:aut-law. The output law transports through an arbitrary
transition word by precomposing the output with the actual state map. -/
theorem framedAverage_transport (hq : 2 ≤ q) (U : Image (M := M))
    (w : List (Fin q)) (o : S → ℂ) (s : U.val) :
    F.framedAverage hq (F.act U w) o (M.imageMap U.val w s) =
      F.framedAverage hq U (fun t => o (M.run w t)) s := by
  let x := (F.frame U).symm s
  have hx : (F.frame (F.act U w)).symm (M.imageMap U.val w s) =
      F.groupTransition U w • x := by
    apply Subtype.ext
    change M.run F.word (M.run w s) = M.run F.word (M.run w (F.frame U x))
    rw [show F.frame U x = s from (F.frame U).apply_symm_apply s]
  unfold framedAverage
  rw [hx, orbitAverage_transport]
  apply congrArg (fun f : F.base → ℂ => orbitAverage (F.carryKernel hq) f x)
  funext v
  rw [F.groupTransition_smul, F.frame_transition]

/-- Paper: b:aut-law. Any transition preserving the original output
also preserves its structured orbit mean. -/
theorem framedAverage_eq_of_output_invariant (hq : 2 ≤ q) (U : Image (M := M))
    (w : List (Fin q)) (o : S → ℂ) (ho : ∀ s : S, o (M.run w s) = o s) (s : U.val) :
    F.framedAverage hq (F.act U w) o (M.imageMap U.val w s) = F.framedAverage hq U o s := by
  rw [F.framedAverage_transport]
  exact congrArg (fun f : S → ℂ => F.framedAverage hq U f s) (funext ho)

/-- Paper: b:aut-law. Structured outputs obey the original uniform
output bound, without any loss depending on the number of states. -/
theorem norm_framedAverage_le (hq : 2 ≤ q) (U : Image (M := M))
    (o : S → ℂ) (B : ℝ) (ho : ∀ s : S, ‖o s‖ ≤ B) (s : U.val) :
    ‖F.framedAverage hq U o s‖ ≤ B :=
  norm_orbitAverage_le _ _ B (fun v => ho _) _

@[simp] theorem framedAverage_const (hq : 2 ≤ q) (U : Image (M := M))
    (c : ℂ) (s : U.val) : F.framedAverage hq U (fun _ => c) s = c :=
  orbitAverage_const _ c _

/-- Paper: b:aut-decomposition. The explicit structured/balanced
decomposition is an exact identity. -/
theorem output_eq_structured_add_balanced (hq : 2 ≤ q) (U : Image (M := M))
    (o : S → ℂ) (s : U.val) :
    o s = F.framedAverage hq U o s + (o s - F.framedAverage hq U o s) := by
  rw [← add_sub_assoc, add_sub_cancel_left]

end
end ResetFrame
end GelfondSarnak.Automata
