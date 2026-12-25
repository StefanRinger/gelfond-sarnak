module

public import GelfondSarnak.Parameters.FormalPolynomial
public import GelfondSarnak.Parameters.Choice

@[expose] public section

/-! # The exact finite coefficient list fed to the analytic step theorem -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets Filter
open scoped BigOperators

/-- Number the original-label and monomial pairs by precisely the paper's `b_u`. -/
def formalCoefficientEquiv (positions pending s k : ℕ) (hk : k ≤ s) :
    (Fin positions × BoundedExponent (1 + pending) (s - k)) ≃ Fin (coefficientCount positions pending s k) :=
  Fintype.equivFinOfCardEq (card_formalCoefficientSlots positions pending s k hk)

/-- The literal padded coefficient list, before division by the child's largest window modulus. -/
def formalCoefficientList {positions pending s k : ℕ} (hk : k ≤ s)
    (P : Fin positions → MvPolynomial (Fin (1 + pending)) ℝ) :
    Fin (coefficientCount positions pending s k) → ℝ :=
  fun i => paddedFormalCoefficient P ((formalCoefficientEquiv positions pending s k hk).symm i)

/-- Paper: `b:sp-formal`, every padded coefficient appears in the numbered list without changing its
value. -/
theorem formalCoefficientList_slot {positions pending s k : ℕ} (hk : k ≤ s)
    (P : Fin positions → MvPolynomial (Fin (1 + pending)) ℝ)
    (i : Fin positions × BoundedExponent (1 + pending) (s - k)) :
    formalCoefficientList hk P ((formalCoefficientEquiv positions pending s k hk) i) =
      (P i.1).coeff (boundedExponentFinsupp i.2) := by
  simp only [formalCoefficientList, Equiv.symm_apply_apply, paddedFormalCoefficient]

/-- Paper: `b:sp-formal`, the list contains every actual nonzero formal coefficient. -/
theorem formalCoefficientList_complete {positions pending s k : ℕ} (hk : k ≤ s)
    (P : Fin positions → MvPolynomial (Fin (1 + pending)) ℝ)
    (hP : ∀ i, (P i).totalDegree ≤ s - k)
    (label : Fin positions) {d : Fin (1 + pending) →₀ ℕ} (hd : d ∈ (P label).support) :
    ∃ i, formalCoefficientList hk P i = (P label).coeff d := by
  obtain ⟨index, hindex⟩ := support_has_boundedExponent (P label) (hP label) hd
  refine ⟨formalCoefficientEquiv positions pending s k hk (label, index), ?_⟩
  rw [formalCoefficientList_slot, hindex]

/-- Paper: `b:sp-formal`, `b:sp-step`, the finite padded tests control every formal coefficient,
including zero coefficients. -/
theorem formalCoefficientList_controls_all {positions pending s k : ℕ} (hk : k ≤ s)
    (P : Fin positions → MvPolynomial (Fin (1 + pending)) ℝ)
    (hP : ∀ i, (P i).totalDegree ≤ s - k)
    {scale gap : ℝ} (hgap : 0 ≤ gap)
    (htests : ∀ i, circleNorm (formalCoefficientList hk P i * scale) ≤ gap)
    (label : Fin positions) (d : Fin (1 + pending) →₀ ℕ) :
    circleNorm ((P label).coeff d * scale) ≤ gap := by
  by_cases hd : d ∈ (P label).support
  · obtain ⟨i, hi⟩ := formalCoefficientList_complete hk P hP label hd
    rw [← hi]
    exact htests i
  · have hz : (P label).coeff d = 0 := by simpa only [MvPolynomial.mem_support_iff, not_not] using hd
    simpa only [hz, zero_mul, circleNorm_zero] using hgap

/-- Paper: `b:sp-formal`, the actual divided derivatives provide exactly the required padded list.
-/
theorem actual_formalCoefficientList_complete {positions pending s k : ℕ} (hk : k ≤ s)
    (P : Fin positions → Polynomial ℝ) (hP : ∀ label, (P label).natDegree ≤ s)
    (A fixedShift : ℝ) (steps : Fin (1 + pending) → ℝ)
    (label : Fin positions) {d : Fin (1 + pending) →₀ ℕ}
    (hd : d ∈ (formalDerivativePolynomial (P label) k A fixedShift steps).support) :
    ∃ i, formalCoefficientList hk (fun label => formalDerivativePolynomial (P label) k A fixedShift steps) i =
      (formalDerivativePolynomial (P label) k A fixedShift steps).coeff d :=
  formalCoefficientList_complete hk _
    (fun label => formalDerivativePolynomial_degree (P label) (hP label) k A fixedShift steps) label hd

/-- Paper: `b:sp-step`, `b:sp-formal`, the analytic step choice applies to every actual formal
polynomial and every positive child modulus. -/
theorem exists_nonroot_formal_step {shape : LocalShape} (fixed : LocalFixed shape)
    {nu tau : ℝ} (hnu : 0 < nu) (htau : 0 < tau)
    (hsmall : tau ≤ fixed.kappa * nu / 1000000)
    (k : ℕ) (hk : 2 ≤ k) (hks : k < shape.degree) (positions pending groups : ℕ) :
    ∀ᶠ N : ℝ in atTop,
      ∀ (P : Fin positions → Polynomial ℝ), (∀ label, (P label).natDegree ≤ shape.degree) →
      ∀ (A fixedShift modulus : ℝ) (steps : Fin (1 + pending) → ℝ) (beta : Fin groups → ℝ),
      ParentNonresonance N nu beta →
        ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ N ^ nu ∧
          (∀ label d, circleNorm
            ((formalDerivativePolynomial (P label) k A fixedShift steps).coeff d * (l : ℝ) ^ k / modulus) ≤
              N ^ (-nodeGamma fixed.kappa nu (coefficientCount positions pending shape.degree k) k)) ∧
          ∀ g, ∀ h : ℤ, 1 ≤ |(h : ℝ)| → |(h : ℝ)| ≤ N ^ (tau / 10) →
            N ^ (-tau / 4) ≤ circleNorm ((h : ℝ) * beta g * (l : ℝ) ^ shape.degree) := by
  filter_upwards [exists_nonroot_step fixed hnu htau hsmall k hk hks
    (coefficientCount positions pending shape.degree k) groups, eventually_ge_atTop (1 : ℝ)] with N hchoice hN
  intro P hP A fixedShift modulus steps beta hparent
  let formal := fun label => formalDerivativePolynomial (P label) k A fixedShift steps
  let coefficients := formalCoefficientList hks.le formal
  obtain ⟨l, hl, hlength, hreturn, hinherit⟩ := hchoice (fun i => coefficients i / modulus) beta hparent
  refine ⟨l, hl, hlength, ?_, hinherit⟩
  intro label d
  have hh := formalCoefficientList_controls_all hks.le formal
    (fun label => formalDerivativePolynomial_degree (P label) (hP label) k A fixedShift steps)
    (Real.rpow_nonneg (zero_le_one.trans hN) _) (scale := (l : ℝ) ^ k / modulus)
    (fun i => by
      convert hreturn i using 1
      congr 1
      dsimp only [coefficients]
      ring) label d
  simpa only [formal, div_eq_mul_inv, mul_assoc] using hh

end GelfondSarnak.Parameters
