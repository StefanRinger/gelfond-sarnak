module

public import GelfondSarnak.Parameters.RootStep

@[expose] public section

/-! # Deterministic prefix-dependent choices of the least successful multiplier -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Filter Targets

/-- Choose the least admissible natural number, using one only when there is no candidate. -/
def firstAdmissible (predicate : ℕ → Prop) : ℕ :=
  if h : ∃ n, predicate n then Nat.find h else 1

/-- Paper: `b:sp-step`, the chosen multiplier satisfies the actual predicate whenever a candidate
exists. -/
theorem firstAdmissible_spec {predicate : ℕ → Prop} (h : ∃ n, predicate n) :
    predicate (firstAdmissible predicate) := by
  rw [firstAdmissible, dif_pos h]
  exact Nat.find_spec h

/-- Paper: `b:sp-step`, the multiplier is the first successful integer. -/
theorem firstAdmissible_min {predicate : ℕ → Prop} {n : ℕ} (hn : predicate n) :
    firstAdmissible predicate ≤ n := by
  have h : ∃ n, predicate n := ⟨n, hn⟩
  rw [firstAdmissible, dif_pos h]
  exact Nat.find_min' h hn

/-- Paper: `b:sp-step`, identical available data give an identical choice. -/
theorem firstAdmissible_congr {predicate predicate' : ℕ → Prop}
    (h : ∀ n, predicate n ↔ predicate' n) :
    firstAdmissible predicate = firstAdmissible predicate' := by
  congr 1
  exact funext (fun n => propext (h n))

/-- All return and inherited tests attached to one finite list of available coefficients. -/
def AdmissibleStep {m groups : ℕ} (N nu tau gamma : ℝ) (degree topDegree : ℕ)
    (coefficients : Fin m → ℝ) (beta : Fin groups → ℝ) (l : ℕ) : Prop :=
  1 ≤ l ∧ (l : ℝ) ≤ N ^ nu ∧
    (∀ i, circleNorm (coefficients i * (l : ℝ) ^ degree) ≤ N ^ (-gamma)) ∧
    ∀ g, ∀ h : ℤ, 1 ≤ |(h : ℝ)| → |(h : ℝ)| ≤ N ^ (tau / 10) →
      N ^ (-tau / 4) ≤ circleNorm ((h : ℝ) * beta g * (l : ℝ) ^ topDegree)

/-- The multiplier is a function only of its explicit prefix data and coefficient lists. -/
def chosenStep {m groups : ℕ} (N nu tau gamma : ℝ) (degree topDegree : ℕ)
    (coefficients : Fin m → ℝ) (beta : Fin groups → ℝ) : ℕ :=
  firstAdmissible (AdmissibleStep N nu tau gamma degree topDegree coefficients beta)

/-- Paper: `b:sp-step`, `b:sp-inherit`, the least nonroot multiplier is supplied by the actual
analytic selection theorem. -/
theorem chosen_nonroot_step_spec {shape : LocalShape} (fixed : LocalFixed shape)
    {nu tau : ℝ} (hnu : 0 < nu) (htau : 0 < tau)
    (hsmall : tau ≤ fixed.kappa * nu / 1000000)
    (degree : ℕ) (hdegree : 2 ≤ degree) (hlower : degree < shape.degree) (m groups : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (coefficients : Fin m → ℝ) (beta : Fin groups → ℝ),
      ParentNonresonance N nu beta →
        AdmissibleStep N nu tau (nodeGamma fixed.kappa nu m degree) degree shape.degree coefficients beta
          (chosenStep N nu tau (nodeGamma fixed.kappa nu m degree) degree shape.degree coefficients beta) := by
  filter_upwards [exists_nonroot_step fixed hnu htau hsmall degree hdegree hlower m groups]
    with N hN
  intro coefficients beta hparent
  exact firstAdmissible_spec (hN coefficients beta hparent)

/-- Paper: `b:sp-step`, `b:sp-root`, the least root multiplier uses precisely the original mixed
tests. -/
theorem chosen_root_step_spec {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {tau : ℝ} (htau : 0 < tau)
    (hsmall : tau ≤ fixed.kappa / 1000000) (groups : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (alpha : ℝ) (beta : Fin groups → ℝ),
      MixedRootNonresonance N fixed.testPower alpha beta →
        AdmissibleStep N 1 tau (nodeGamma fixed.kappa 1 1 shape.degree) shape.degree shape.degree
          (fun _ : Fin 1 => alpha) beta
          (chosenStep N 1 tau (nodeGamma fixed.kappa 1 1 shape.degree) shape.degree shape.degree
            (fun _ : Fin 1 => alpha) beta) := by
  filter_upwards [exists_root_step fixed hs htau hsmall groups] with N hN
  intro alpha beta hroot
  apply firstAdmissible_spec
  obtain ⟨l, hl, hN, hreturn, hinherit⟩ := hN alpha beta hroot
  refine ⟨l, hl, ?_, ?_, hinherit⟩
  · simpa only [Real.rpow_one] using hN
  · exact fun _ => hreturn

/-- Paper: `b:sp-step`, equality of all permitted prefix data implies equality of the chosen
multiplier. -/
theorem chosenStep_eq_of_coefficients_eq {m groups : ℕ} (N nu tau gamma : ℝ)
    (degree topDegree : ℕ) {coefficients coefficients' : Fin m → ℝ} {beta beta' : Fin groups → ℝ}
    (hcoefficients : ∀ i, coefficients i = coefficients' i) (hbeta : ∀ g, beta g = beta' g) :
    chosenStep N nu tau gamma degree topDegree coefficients beta =
      chosenStep N nu tau gamma degree topDegree coefficients' beta' := by
  rw [funext hcoefficients, funext hbeta]

end GelfondSarnak.Parameters
