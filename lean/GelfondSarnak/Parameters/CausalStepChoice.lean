module

public import GelfondSarnak.Parameters.StepInterfaces

@[expose] public section

/-! # Uniform analytic step choices for a finite causal processing plan -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets Filter

/-- The finite numeric metadata needed for a causal sequence of child steps.
Index zero denotes the effective root step; child `i` receives index `i+1`. -/
structure CausalStepPlan {shape : LocalShape} (fixed : LocalFixed shape) (count : ℕ) where
  parent : Fin count → ℕ
  parent_le : ∀ i, parent i ≤ i.val
  scale : ℕ → ℝ
  scale_zero : scale 0 = 1
  scale_pos : ∀ i, i ≤ count → 0 < scale i
  order : Fin count → ℕ
  coefficients : Fin count → ℕ
  coefficients_pos : ∀ i, 0 < coefficients i
  root_order : ∀ i, parent i = 0 → order i = shape.degree
  root_coefficients : ∀ i, parent i = 0 → coefficients i = 1
  nonroot_order : ∀ i, parent i ≠ 0 → 2 ≤ order i ∧ order i < shape.degree
  child_margin : ∀ i, scale (i.val + 1) ≤ fixed.kappa * scale (parent i) / 1000000

/-- The real coefficient list may depend on the previously constructed integer steps. -/
abbrev CausalCoefficients {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) := (i : Fin count) → (ℕ → ℕ) → Fin (plan.coefficients i) → ℝ

/-- The common top coefficient tested in every inherited condition. -/
def causalTopCoefficient {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (C modulus : ℝ) (steps : ℕ → ℕ) (i : Fin count) : ℝ :=
  C * (steps (plan.parent i) : ℝ) ^ shape.degree / modulus

/-- The only coefficient at a root child, written using the fixed positive cardinality. -/
def causalRootCoefficient {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    {plan : CausalStepPlan fixed count} (coefficients : CausalCoefficients plan)
    (steps : ℕ → ℕ) (i : Fin count) : ℝ :=
  coefficients i steps ⟨0, plan.coefficients_pos i⟩

/-- The total deterministic multiplier function uses only the supplied coefficient and step data. -/
def causalMultiplier {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ) (coefficients : CausalCoefficients plan)
    (steps : ℕ → ℕ) (i : Fin count) : ℕ :=
  if plan.parent i = 0 then
    chosenStep N 1 (plan.scale (i.val + 1)) (nodeGamma fixed.kappa 1 1 shape.degree)
      shape.degree shape.degree (fun _ : Fin 1 => causalRootCoefficient coefficients steps i)
      (fun _ : Fin 1 => causalTopCoefficient plan C modulus steps i)
  else
    chosenStep N (plan.scale (plan.parent i)) (plan.scale (i.val + 1))
      (nodeGamma fixed.kappa (plan.scale (plan.parent i)) (plan.coefficients i) (plan.order i))
      (plan.order i) shape.degree (coefficients i steps)
      (fun _ : Fin 1 => causalTopCoefficient plan C modulus steps i)

/-- The analytic premise at an edge is the original mixed root condition or the already inherited
parent condition. -/
def CausalInputValid {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ) (coefficients : CausalCoefficients plan)
    (steps : ℕ → ℕ) (i : Fin count) : Prop :=
  if plan.parent i = 0 then
    MixedRootNonresonance N fixed.testPower (causalRootCoefficient coefficients steps i)
      (fun _ : Fin 1 => causalTopCoefficient plan C modulus steps i)
  else
    ParentNonresonance N (plan.scale (plan.parent i))
      (fun _ : Fin 1 => causalTopCoefficient plan C modulus steps i)

/-- Paper: `b:sp-step`, `b:sp-inherit`, the analytic choices are uniform over every edge and
every available data prefix. -/
theorem eventually_causalMultiplier_spec {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {count : ℕ} (plan : CausalStepPlan fixed count) :
    ∀ᶠ N : ℝ in atTop, ∀ (C modulus : ℝ) (coefficients : CausalCoefficients plan)
      (steps : ℕ → ℕ) (i : Fin count), CausalInputValid plan N C modulus coefficients steps i →
      AdmissibleStep N (plan.scale (plan.parent i)) (plan.scale (i.val + 1))
        (nodeGamma fixed.kappa (plan.scale (plan.parent i)) (plan.coefficients i) (plan.order i))
        (plan.order i) shape.degree (coefficients i steps)
        (fun _ : Fin 1 => causalTopCoefficient plan C modulus steps i)
        (causalMultiplier plan N C modulus coefficients steps i) := by
  have heach (i : Fin count) : ∀ᶠ N : ℝ in atTop, ∀ (C modulus : ℝ) (coefficients : CausalCoefficients plan)
      (steps : ℕ → ℕ), CausalInputValid plan N C modulus coefficients steps i →
      AdmissibleStep N (plan.scale (plan.parent i)) (plan.scale (i.val + 1))
        (nodeGamma fixed.kappa (plan.scale (plan.parent i)) (plan.coefficients i) (plan.order i))
        (plan.order i) shape.degree (coefficients i steps)
        (fun _ : Fin 1 => causalTopCoefficient plan C modulus steps i)
        (causalMultiplier plan N C modulus coefficients steps i) := by
    have htau := plan.scale_pos (i.val + 1) (by omega)
    have hnu := plan.scale_pos (plan.parent i) ((plan.parent_le i).trans (by omega))
    by_cases hroot : plan.parent i = 0
    · have hnuone : plan.scale (plan.parent i) = 1 := by rw [hroot, plan.scale_zero]
      have hsmall : plan.scale (i.val + 1) ≤ fixed.kappa / 1000000 := by
        simpa only [hnuone, mul_one] using plan.child_margin i
      filter_upwards [chosen_root_step_spec fixed hs htau hsmall 1] with N hchoice
      intro C modulus coefficients steps hvalid
      have hh := hchoice (causalRootCoefficient coefficients steps i)
        (fun _ : Fin 1 => causalTopCoefficient plan C modulus steps i)
        (by simpa only [CausalInputValid, if_pos hroot] using hvalid)
      rcases hh with ⟨hl, hlength, hreturn, hinherit⟩
      have horder := plan.root_order i hroot
      have hcount := plan.root_coefficients i hroot
      simp only [causalMultiplier, if_pos hroot, AdmissibleStep]
      refine ⟨hl, ?_, ?_, hinherit⟩
      · simpa only [hnuone] using hlength
      · intro j
        have hj : j = ⟨0, plan.coefficients_pos i⟩ := Fin.ext (by have := j.isLt; omega)
        simpa only [hnuone, horder, hcount, hj, causalRootCoefficient] using hreturn 0
    · have horder := plan.nonroot_order i hroot
      filter_upwards [chosen_nonroot_step_spec fixed hnu htau (plan.child_margin i)
        (plan.order i) horder.1 horder.2 (plan.coefficients i) 1] with N hchoice
      intro C modulus coefficients steps hvalid
      simpa only [causalMultiplier, if_neg hroot] using
        hchoice (coefficients i steps) (fun _ : Fin 1 => causalTopCoefficient plan C modulus steps i)
          (by simpa only [CausalInputValid, if_neg hroot] using hvalid)
  filter_upwards [Filter.eventually_all.mpr heach] with N hN
  exact fun C modulus coefficients steps i => hN i C modulus coefficients steps

end GelfondSarnak.Parameters
