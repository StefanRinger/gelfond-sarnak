module

public import GelfondSarnak.Parameters.CausalStepChoice

@[expose] public section

/-! # Constructing all child steps from their causal prefixes -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets Filter

/-- The finite recursion fills child entries in order and leaves all earlier entries untouched. -/
def causalSteps {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ) (coefficients : CausalCoefficients plan)
    (rootStep : ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun _ => rootStep
  | k + 1 =>
    let previous := causalSteps plan N C modulus coefficients rootStep k
    if h : k < count then
      let i : Fin count := ⟨k, h⟩
      Function.update previous (k + 1)
        (previous (plan.parent i) * causalMultiplier plan N C modulus coefficients previous i)
    else previous

/-- Paper: `b:sp-step`, one causal extension leaves every earlier child step unchanged. -/
theorem causalSteps_previous {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ) (coefficients : CausalCoefficients plan)
    (rootStep k j : ℕ) (hj : j ≤ k) :
    causalSteps plan N C modulus coefficients rootStep (k + 1) j =
      causalSteps plan N C modulus coefficients rootStep k j := by
  simp only [causalSteps]
  split_ifs
  · exact Function.update_of_ne (by omega : j ≠ k + 1) _ _
  · rfl

/-- Paper: `b:sp-step`, all later choices preserve the entire already constructed prefix. -/
theorem causalSteps_stable {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ) (coefficients : CausalCoefficients plan)
    (rootStep : ℕ) {k n j : ℕ} (hkn : k ≤ n) (hj : j ≤ k) :
    causalSteps plan N C modulus coefficients rootStep n j =
      causalSteps plan N C modulus coefficients rootStep k j := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih => rw [causalSteps_previous plan N C modulus coefficients rootStep n j (hj.trans hkn), ih]

/-- Paper: `b:sp-step`, the effective root step remains exactly `R_0`. -/
theorem causalSteps_root {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ) (coefficients : CausalCoefficients plan)
    (rootStep n : ℕ) : causalSteps plan N C modulus coefficients rootStep n 0 = rootStep :=
  causalSteps_stable plan N C modulus coefficients rootStep (Nat.zero_le n) le_rfl

/-- Paper: `b:sp-step`, every child is assigned exactly its parent step times the selected
multiplier. -/
theorem causalSteps_child {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ) (coefficients : CausalCoefficients plan)
    (rootStep : ℕ) (i : Fin count) :
    causalSteps plan N C modulus coefficients rootStep (i.val + 1) (i.val + 1) =
      causalSteps plan N C modulus coefficients rootStep i.val (plan.parent i) *
        causalMultiplier plan N C modulus coefficients
          (causalSteps plan N C modulus coefficients rootStep i.val) i := by
  simp only [causalSteps, dif_pos i.isLt, Function.update_self]

/-- The original root tests are required only on the prefix actually used by each root choice. -/
def CausalRootTests {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ) (coefficients : CausalCoefficients plan)
    (rootStep : ℕ) : Prop :=
  ∀ i : Fin count, plan.parent i = 0 →
    MixedRootNonresonance N fixed.testPower
      (causalRootCoefficient coefficients (causalSteps plan N C modulus coefficients rootStep i.val) i)
      (fun _ : Fin 1 => C * (rootStep : ℝ) ^ shape.degree / modulus)

/-- Every constructed nonroot step has the original inherited tests at its prescribed scale. -/
def CausalPrefixValid {shape : LocalShape} {fixed : LocalFixed shape} {count : ℕ}
    (plan : CausalStepPlan fixed count) (N C modulus : ℝ) (steps : ℕ → ℕ) (length : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ length →
    ParentNonresonance N (plan.scale j) (fun _ : Fin 1 => C * (steps j : ℝ) ^ shape.degree / modulus)

/-- Paper: `b:sp-inherit`, the causal recursion obtains every parent premise from its previously
proved child tests. -/
theorem causalPrefixValid_all {shape : LocalShape} (fixed : LocalFixed shape) {count : ℕ}
    (plan : CausalStepPlan fixed count) {N C modulus : ℝ} (hN : 1 ≤ N)
    (coefficients : CausalCoefficients plan) (rootStep : ℕ)
    (hroot : CausalRootTests plan N C modulus coefficients rootStep)
    (hchoice : ∀ (steps : ℕ → ℕ) (i : Fin count), CausalInputValid plan N C modulus coefficients steps i →
      AdmissibleStep N (plan.scale (plan.parent i)) (plan.scale (i.val + 1))
        (nodeGamma fixed.kappa (plan.scale (plan.parent i)) (plan.coefficients i) (plan.order i))
        (plan.order i) shape.degree (coefficients i steps)
        (fun _ : Fin 1 => causalTopCoefficient plan C modulus steps i)
        (causalMultiplier plan N C modulus coefficients steps i)) :
    ∀ k, k ≤ count → CausalPrefixValid plan N C modulus
      (causalSteps plan N C modulus coefficients rootStep k) k := by
  intro k hk
  induction k with
  | zero => intro j hj hjzero; omega
  | succ k ih =>
    have hklt : k < count := by omega
    let i : Fin count := ⟨k, hklt⟩
    have hprevious := ih (by omega)
    have hinput : CausalInputValid plan N C modulus coefficients
        (causalSteps plan N C modulus coefficients rootStep k) i := by
      unfold CausalInputValid
      split_ifs with hparent
      · have hh := hroot i hparent
        simpa only [causalTopCoefficient, hparent, causalSteps_root, i] using hh
      · exact hprevious (plan.parent i) (by omega) (plan.parent_le i)
    have hstep := hchoice (causalSteps plan N C modulus coefficients rootStep k) i hinput
    intro j hj hjk
    by_cases hjnew : j = k + 1
    · subst j
      have hstrong : ∀ g : Fin 1, ∀ h : ℤ, 1 ≤ |(h : ℝ)| →
          |(h : ℝ)| ≤ N ^ (plan.scale (k + 1) / 10) →
          N ^ (-plan.scale (k + 1) / 4) ≤
            circleNorm ((h : ℝ) * (C *
              (causalSteps plan N C modulus coefficients rootStep (k + 1) (k + 1) : ℝ) ^ shape.degree / modulus)) := by
        intro g h hpos hbound
        have hh := hstep.2.2.2 g h hpos hbound
        rw [show k + 1 = i.val + 1 from rfl, causalSteps_child]
        simp only [Nat.cast_mul, mul_pow]
        convert hh using 1
        congr 1
        dsimp only [causalTopCoefficient]
        ring
      apply strong_inheritance_at_actual_exponent hN
        (by linarith [plan.scale_pos (k + 1) (by omega)] : plan.scale (k + 1) / 2 ≤ plan.scale (k + 1))
        le_rfl _ hstrong
    · have hjold : j ≤ k := by omega
      have hh := hprevious j hj hjold
      simpa only [causalSteps_previous plan N C modulus coefficients rootStep k j hjold] using hh

/-- Paper: `b:sp-step`, `b:sp-inherit`, one fixed scale threshold suffices for the complete finite
causal recursion. -/
theorem eventually_causalPrefixValid {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {count : ℕ} (plan : CausalStepPlan fixed count) :
    ∀ᶠ N : ℝ in atTop, ∀ (C modulus : ℝ) (coefficients : CausalCoefficients plan) (rootStep : ℕ),
      CausalRootTests plan N C modulus coefficients rootStep →
      ∀ k, k ≤ count → CausalPrefixValid plan N C modulus
        (causalSteps plan N C modulus coefficients rootStep k) k := by
  filter_upwards [eventually_causalMultiplier_spec fixed hs plan, eventually_ge_atTop (1 : ℝ)] with N hchoice hN
  intro C modulus coefficients rootStep hroot
  exact causalPrefixValid_all fixed plan hN coefficients rootStep hroot (hchoice C modulus coefficients)

end GelfondSarnak.Parameters
