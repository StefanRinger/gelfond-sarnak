import GelfondSarnak.Automata.RudinShapiroGroup
import GelfondSarnak.Automata.LSDOutput
import Mathlib.Tactic.NormNum

/-!
# Exact fair orbit laws for Rudin--Shapiro

The law uses the actual generic carry kernel and frames. Its finite sum
is reindexed by the proved two-element enumeration. Every padded word,
including the empty original word, therefore has the same fair output law.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.RudinShapiro

noncomputable section
open Classical
open scoped BigOperators

/-- The exact two-element enumeration of the canonical carry kernel. -/
def carryBoolEquiv (hq : 2 ≤ 2) : resetFrame.carryKernel hq ≃ Bool where
  toFun k := groupBoolEquiv (k : resetFrame.transitionGroup)
  invFun b := ⟨groupBoolEquiv.symm b, by rw [carryKernel_eq_top]; trivial⟩
  left_inv k := Subtype.ext (groupBoolEquiv.symm_apply_apply k.val)
  right_inv b := groupBoolEquiv.apply_symm_apply b

@[simp] theorem carryBoolEquiv_symm_coe (hq : 2 ≤ 2) (b : Bool) :
    ((carryBoolEquiv hq).symm b : resetFrame.transitionGroup) =
      if b then flipElement else 1 := rfl

theorem carryKernel_card (hq : 2 ≤ 2) : Fintype.card (resetFrame.carryKernel hq) = 2 := by
  rw [Fintype.card_congr (carryBoolEquiv hq)]
  decide

/-- Paper: b:rudin-shapiro. The two actual carry-kernel elements
give opposite output letters on every state in either minimal image. -/
theorem carry_output (hq : 2 ≤ 2) (c : Bool) (s : (minimalImage c).val) (b : Bool) :
    output (resetFrame.frame (minimalImage c)
      (((carryBoolEquiv hq).symm b : resetFrame.transitionGroup) •
        (resetFrame.frame (minimalImage c)).symm s)) =
      if b then !(s : State).1 else (s : State).1 := by
  cases b
  · change output (resetFrame.frame (minimalImage c)
      ((1 : resetFrame.transitionGroup) • (resetFrame.frame (minimalImage c)).symm s)) = (s : State).1
    rw [one_smul]
    exact congrArg (fun t : (minimalImage c).val => output (t : State))
      ((resetFrame.frame (minimalImage c)).apply_symm_apply s)
  · change output (resetFrame.frame (minimalImage c)
      (flipElement • (resetFrame.frame (minimalImage c)).symm s)) = !(s : State).1
    change (resetFrame.frame (minimalImage c)
      (flipElement • (resetFrame.frame (minimalImage c)).symm s) : State).1 = _
    rw [frame_apply_coe]
    change ((flipElement : Equiv.Perm resetFrame.base)
      ((resetFrame.frame (minimalImage c)).symm s) : State).1 = _
    have hs := resetFrame.frame_symm_apply_coe (minimalImage c) s
    change ((resetFrame.frame (minimalImage c)).symm s : State) = ((s : State).1, false) at hs
    rw [flipElement_coe, baseFlip_apply_coe, hs]

/-- The exact fair probability law on the two output letters. -/
def fairLaw : OutputLaw Bool where
  mass _ := 1 / 2
  nonnegative _ := by norm_num
  total_mass := by norm_num [Fintype.sum_bool]

/-- Paper: b:rudin-shapiro. Each coordinate of every actual
minimal-image orbit law is exactly one half. -/
theorem framedLaw_mass_half (hq : 2 ≤ 2) (c : Bool) (s : (minimalImage c).val) (b : Bool) :
    (resetFrame.framedLaw hq (minimalImage c) output s).mass b = (1 / 2 : ℝ) := by
  classical
  simp only [ResetFrame.framedLaw, OutputLaw.uniformImage]
  rw [← Equiv.sum_comp (carryBoolEquiv hq).symm]
  rw [carryKernel_card]
  simp only [carry_output, Fintype.sum_bool]
  cases hp : (s : State).1 <;> cases b <;> norm_num [hp]

/-- Paper: b:rudin-shapiro. The complete actual finite law is
fair on both letters at every state of either minimum-rank image. -/
theorem framedLaw_eq_fair (hq : 2 ≤ 2) (U : ResetFrame.Image (M := machine)) (s : U.val) :
    resetFrame.framedLaw hq U output s = fairLaw := by
  obtain ⟨c, hc⟩ := (minimalImage_iff U.val).mp U.property
  have hU : U = minimalImage c := Subtype.ext hc
  subst U
  apply OutputLaw.ext
  intro b
  exact framedLaw_mass_half hq c s b

/-- Paper: b:rudin-shapiro. One final zero already forces the
zero minimal image, uniformly in the earlier actual word. -/
theorem image_univ_append_zero (w : List (Fin 2)) :
    machine.image Finset.univ (w ++ [0]) = stateImage false := by
  rw [machine.image_append]
  rcases image_univ_word w with h | ⟨c, h⟩
  · rw [h]
    exact image_univ_digit false
  · rw [h]
    exact image_stateImage_digit c false

/-- The prescribed number-of-states padding ends at the zero image. -/
theorem image_univ_padding (w : List (Fin 2)) :
    machine.image Finset.univ (w ++ List.replicate (Fintype.card State) (0 : Fin 2)) =
      stateImage false := by
  have hpad : List.replicate (Fintype.card State) (0 : Fin 2) =
      List.replicate 3 (0 : Fin 2) ++ [0] := by decide
  rw [hpad, ← List.append_assoc, image_univ_append_zero]

/-- Paper: b:rudin-shapiro. Every actual padded word law is
exactly fair, with no exception at zero or at short words. -/
theorem paddedWordLaw_eq_fair (hq : 2 ≤ 2) (w : List (Fin 2)) :
    resetFrame.paddedWordLaw hq 0 output w = fairLaw := by
  have hmin : machine.MinimalImage
      (machine.image Finset.univ (w ++ List.replicate (Fintype.card State) (0 : Fin 2))) := by
    rw [image_univ_padding]
    exact minimal_stateImage false
  unfold ResetFrame.paddedWordLaw ResetFrame.wordLaw
  rw [dif_pos hmin]
  exact framedLaw_eq_fair hq _ _

/-- Paper: b:rudin-shapiro. The actual natural-input structured
law is fair for every input; this is the finite certificate supplied to
the separate normality theorem. -/
theorem natural_structured_law_eq_fair (hq : 2 ≤ 2) (n : ℕ) :
    machine.tracked.lsdOutput hq (resetFrame.paddedStateLaw hq 0 output) n = fairLaw := by
  rw [resetFrame.structured_law_is_finite_state, paddedWordLaw_eq_fair]

/-- Paper: b:rudin-shapiro. The scalar sign output has zero
mean under the certified actual output law. -/
theorem fairLaw_sign_mean : fairLaw.expectation (fun b => if b then (-1 : ℂ) else 1) = 0 := by
  norm_num [OutputLaw.expectation, fairLaw, Fintype.sum_bool]

end
end GelfondSarnak.Automata.RudinShapiro
