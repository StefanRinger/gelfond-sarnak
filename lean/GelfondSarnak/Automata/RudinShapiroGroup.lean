import GelfondSarnak.Automata.RudinShapiroMachine
import GelfondSarnak.Automata.CarryQuotient

/-!
# The actual Rudin--Shapiro transition and carry groups

The noncomputable generic frames are identified from their proved reset
property. The resulting finite tables determine the complete generated
group and both canonical kernels, without replacing them by model groups.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.RudinShapiro

noncomputable section
open Classical

def minimalImage (b : Bool) : ResetFrame.Image (M := machine) :=
  ⟨stateImage b, minimal_stateImage b⟩

@[simp] theorem baseImage_eq : resetFrame.baseImage = minimalImage false := rfl

def baseState (p : Bool) : resetFrame.base := ⟨(p, false), by simp [resetFrame]⟩

@[simp] theorem baseState_coe (p : Bool) : (baseState p : State) = (p, false) := rfl

theorem base_state_second (v : resetFrame.base) : (v : State).2 = false :=
  (mem_stateImage false v).mp v.property

/-- Paper: b:rudin-shapiro. The generic reset frame has exactly
the advertised coordinate formula on either actual minimal image. -/
theorem frame_apply_coe (b : Bool) (v : resetFrame.base) :
    (resetFrame.frame (minimalImage b) v : State) = ((v : State).1, b) := by
  apply Prod.ext
  · have h := congrArg Prod.fst (resetFrame.run_reset_frame (minimalImage b) v)
    change (resetFrame.frame (minimalImage b) v : State).1 = (v : State).1 at h
    exact h
  · exact (mem_stateImage b _).mp (resetFrame.frame (minimalImage b) v).property

/-- The transposition of the actual two-element base fibre. -/
def baseFlip : Equiv.Perm resetFrame.base where
  toFun v := baseState (!(v : State).1)
  invFun v := baseState (!(v : State).1)
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · simp [baseState]
    · exact (base_state_second v).symm
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · simp [baseState]
    · exact (base_state_second v).symm

@[simp] theorem baseFlip_apply_coe (v : resetFrame.base) :
    (baseFlip v : State) = (!(v : State).1, false) := rfl

theorem baseFlip_mul_self : baseFlip * baseFlip = 1 := by
  apply Equiv.ext
  intro v
  exact baseFlip.left_inv v

theorem baseFlip_ne_one : baseFlip ≠ 1 := by
  intro h
  have hbad := congrArg (fun e : Equiv.Perm resetFrame.base => (e (baseState false) : State).1) h
  change true = false at hbad
  cases hbad

/-- Paper: b:rudin-shapiro. The complete actual framed digit
table is identity except at image one and digit one. -/
theorem transition_digit (b c : Bool) :
    resetFrame.transition (minimalImage b) [digit c] =
      if b && c then baseFlip else 1 := by
  apply Equiv.ext
  intro v
  apply Subtype.ext
  rw [resetFrame.transition_apply_coe, frame_apply_coe]
  rcases v with ⟨⟨p, t⟩, hv⟩
  have ht : t = false := (mem_stateImage false (p, t)).mp hv
  subst t
  cases b <;> cases c <;> cases p <;> rfl

/-- The transposition as an element of the actual generated transition group. -/
def flipElement : resetFrame.transitionGroup :=
  resetFrame.groupTransition (minimalImage true) [digit true]

@[simp] theorem flipElement_coe : (flipElement : Equiv.Perm resetFrame.base) = baseFlip := by
  change resetFrame.transition (minimalImage true) [digit true] = baseFlip
  simpa only [Bool.and_self, Bool.true_eq, if_true] using transition_digit true true

theorem flipElement_mul_self : flipElement * flipElement = 1 := by
  apply Subtype.ext
  simpa only [Subgroup.coe_mul, flipElement_coe, Subgroup.coe_one] using baseFlip_mul_self

theorem flipElement_ne_one : flipElement ≠ 1 := by
  intro h
  apply baseFlip_ne_one
  have hc := congrArg (fun g : resetFrame.transitionGroup => (g : Equiv.Perm resetFrame.base)) h
  simpa only [flipElement_coe, Subgroup.coe_one] using hc

theorem groupTransition_digit (b c : Bool) :
    resetFrame.groupTransition (minimalImage b) [digit c] =
      if b && c then flipElement else 1 := by
  apply Subtype.ext
  change resetFrame.transition (minimalImage b) [digit c] = _
  rw [transition_digit]
  by_cases h : (b && c) = true
  · simp only [if_pos h, flipElement_coe]
  · simp only [if_neg h, Subgroup.coe_one]

theorem digit_as_bool (d : Fin 2) : ∃ c : Bool, d = digit c :=
  (by decide : ∀ d : Fin 2, ∃ c : Bool, d = digit c) d

theorem groupTransition_digit_cases (U : ResetFrame.Image (M := machine)) (d : Fin 2) :
    resetFrame.groupTransition U [d] = 1 ∨ resetFrame.groupTransition U [d] = flipElement := by
  obtain ⟨b, hb⟩ := (minimalImage_iff U.val).mp U.property
  have hU : U = minimalImage b := Subtype.ext hb
  rw [hU]
  obtain ⟨c, rfl⟩ := digit_as_bool d
  cases b <;> cases c <;> simp [groupTransition_digit]

/-- Paper: b:rudin-shapiro. The actual generated group contains
exactly the identity and the transposition. -/
theorem transitionGroup_cases (g : resetFrame.transitionGroup) : g = 1 ∨ g = flipElement := by
  have hword : ∀ w : List (Fin 2), ∀ U : ResetFrame.Image (M := machine),
      resetFrame.groupTransition U w = 1 ∨ resetFrame.groupTransition U w = flipElement := by
    intro w
    induction w with
    | nil => intro U; exact Or.inl (resetFrame.groupTransition_nil U)
    | cons d w ih =>
      intro U
      rw [show d :: w = [d] ++ w from rfl, resetFrame.groupTransition_append]
      rcases ih (resetFrame.act U [d]) with h | h <;>
        rcases groupTransition_digit_cases U d with k | k <;>
          simp [h, k, flipElement_mul_self]
  obtain ⟨w, _, hw⟩ := resetFrame.exists_loop g
  rw [← hw]
  exact hword w _

/-- An exact two-element enumeration of the actual generated group. -/
def groupBoolEquiv : resetFrame.transitionGroup ≃ Bool where
  toFun g := if g = 1 then false else true
  invFun b := if b then flipElement else 1
  left_inv g := by
    rcases transitionGroup_cases g with rfl | rfl <;> simp [flipElement_ne_one]
  right_inv b := by cases b <;> simp [flipElement_ne_one]

/-- Paper: b:rudin-shapiro. The actual transition group is the
two-element group generated by the nonidentity involution. -/
theorem transitionGroup_card : Fintype.card resetFrame.transitionGroup = 2 := by
  rw [Fintype.card_congr groupBoolEquiv]
  decide

theorem baseDigit_eq_one (d : Fin 2) : resetFrame.baseDigit d = 1 := by
  change resetFrame.groupTransition resetFrame.baseImage [d] = 1
  rw [baseImage_eq]
  obtain ⟨c, rfl⟩ := digit_as_bool d
  cases c <;> simp [groupTransition_digit]

/-- Paper: b:rudin-shapiro. K₁ is the whole actual transition
group; all its generators occur as image-dependence defects. -/
theorem imageKernel_eq_top : resetFrame.imageKernel = ⊤ := by
  have hword : ∀ w : List (Fin 2), ∀ U : ResetFrame.Image (M := machine),
      resetFrame.groupTransition U w ∈ resetFrame.imageKernel := by
    intro w
    induction w with
    | nil => intro U; simpa only [resetFrame.groupTransition_nil] using resetFrame.imageKernel.one_mem
    | cons d w ih =>
      intro U
      have hgen := resetFrame.image_relation_mem U d
      rw [baseDigit_eq_one, inv_one, mul_one] at hgen
      rw [show d :: w = [d] ++ w from rfl, resetFrame.groupTransition_append]
      exact resetFrame.imageKernel.mul_mem (ih _) hgen
  apply top_unique
  intro g _
  obtain ⟨w, _, hw⟩ := resetFrame.exists_loop g
  rw [← hw]
  exact hword w _

/-- Paper: b:rudin-shapiro. The canonical carry kernel K is the
whole actual group, not a separately postulated balanced subgroup. -/
theorem carryKernel_eq_top (hq : 2 ≤ 2) : resetFrame.carryKernel hq = ⊤ := by
  apply top_unique
  intro g _
  apply resetFrame.imageKernel_le_carryKernel hq
  rw [imageKernel_eq_top]
  trivial

@[simp] theorem zeroElement_eq_one (hq : 2 ≤ 2) : resetFrame.zeroElement hq = 1 :=
  baseDigit_eq_one _

@[simp] theorem increment_eq_one (hq : 2 ≤ 2) : resetFrame.increment hq = 1 := by
  simp [ResetFrame.increment, baseDigit_eq_one]

/-- Paper: b:rudin-shapiro. Both arithmetic quotient orders are one. -/
theorem quotient_orders (hq : 2 ≤ 2) :
    resetFrame.incrementOrder hq = 1 ∧ resetFrame.zeroOrder hq = 1 := by
  simp [ResetFrame.incrementOrder, ResetFrame.zeroOrder]

end
end GelfondSarnak.Automata.RudinShapiro
