module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.SelectedLeading
public import GelfondSarnak.Transfer.PolynomialRows.Slopes.WeightedTests

@[expose] public section

/-! Actual original polynomial slopes under the genuine constraint law.
The auxiliary weight degree may exceed the degree of the input polynomial;
the actual selected leading degrees and coefficients are derived here. -/
set_option autoImplicit false
open scoped BigOperators
universe v
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters Drawing TestGeometry

/-- Paper: b:sp-avoid, b:sp-marg, b:sp-mix, b:mb-slopeleading, b:mb-slopedifference. The actual
original slope polynomials have all lower tests outside one original weighted event. The remaining
hypothesis is the linear row avoidance. The auxiliary weight degree is independent of the degree of
the original polynomial. -/
theorem eventually_actual_polynomial_lower_tests {κ : Type*} [Fintype κ]
    (order : κ → ℕ) (degree auxiliaryDegree B : ℕ)
    (hdegree : 2 ≤ degree) (hauxiliary : degree ≤ auxiliaryDegree)
    (hB : auxiliaryDegree + 10 ≤ B)
    (horderPos : ∀ a, 1 ≤ order a) (horder : ∀ a, order a ≤ auxiliaryDegree)
    (hcount : ∑ a, order a ≤ B) {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF auxiliaryDegree B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ (denominator D M : ℕ)
      (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M) (hMD : M ∣ D ^ 2),
      (denominator : ℝ) ≤ (Y ^ zeta) ^ (rowOmega auxiliaryDegree ^ 4) →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC auxiliaryDegree : ℝ) + 1) →
      ∀ value : κ → ℝ,
        RowNonresonance value ((Y ^ zeta) ^ (weightF auxiliaryDegree B : ℝ)) (Y ^ (-tau)) →
      ∀ (target : ConstraintLabel order → ℝ) (A : ℤ),
        let U := ⌊Y ^ (2 * tau)⌋₊
        let data := constraintCoordinates order auxiliaryDegree denominator D M hdenominator hD hM horder hMD
        let radius := constraintRadius order auxiliaryDegree (Y ^ zeta)
        let weight := data.weight radius value target
        ∃ law : FiniteLaw (Fin U),
          (∀ i, law.weight i = weight (A + i.val) / ∑ j : Fin U, weight (A + j.val)) ∧
          ∀ (Label : Type v) [Fintype Label] (H Q : ℕ),
            2 ≤ Q → (Q : ℝ) ≤ (Y ^ zeta) ^ (rowOmega auxiliaryDegree ^ 4) →
          ∀ (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop),
            (∀ label, lowerHeight label ≤ H) →
          ∀ (P : ℝ[X]), P.natDegree ≤ degree →
          ∀ (multiplier position : Label → ℝ) (center b : ℝ)
            (modulus : Label → ℕ → ℝ) (reference : Label) (retainedModulus : ℝ),
            (∀ i : lowerTestFamily H Q lowerHeight near,
              ∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * rowOmega auxiliaryDegree) →
                LinearRowAvoidance value
                  (fun a => linearConstraintMultiplier auxiliaryDegree denominator (order a))
                  ((Y ^ zeta) ^ (40 * (weightG auxiliaryDegree B : ℝ)))
                  ((z : ℝ) * selectedSlopeBeta degree (P.coeff degree) multiplier position b D
                    modulus reference retainedModulus i.val)
                  (Y ^ (-(3 * tau / 2)))) →
          ∀ (hZ : 0 < ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊) (origin : ℤ),
            letI : NeZero ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊ := ⟨hZ.ne'⟩
            let slope := fun i : Fin U =>
              originalSlopePolynomial P multiplier position center b D (((A + i.val : ℤ) : ℝ))
            (law.prod (FiniteLaw.uniform (Fin ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊))).real
              (fun p => if p ∈ lowerSlopeBadSet H Q ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊ lowerHeight near
                slope modulus reference retainedModulus origin then 1 else 0) ≤
                  144 * (Fintype.card Label : ℝ) * H / Q ∧
            ∀ p : Fin U × Fin ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊,
              p ∉ lowerSlopeBadSet H Q ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊ lowerHeight near
                slope modulus reference retainedModulus origin →
              OriginalLowerTests lowerHeight near Q
                (fun label => (slope p.1 label).eval (((origin + p.2.val : ℤ) : ℝ)))
                modulus reference retainedModulus := by
  filter_upwards [eventually_actual_weighted_lower_test_event order auxiliaryDegree B
    (by omega) hB horderPos horder hcount htau hzeta hsmall] with Y htests
  intro denominator D M hdenominator hD hM hMD hdenominatorHeight hDHeight value hvalue target A
  obtain ⟨law, hweight, htests⟩ := htests denominator D M hdenominator hD hM hMD
    hdenominatorHeight hDHeight value hvalue target A
  refine ⟨law, hweight, ?_⟩
  intro Label _ H Q hQ hQheight lowerHeight near hheight P hP multiplier position center b
    modulus reference retainedModulus havoid hZ origin
  exact htests Label H Q hQ hQheight lowerHeight near hheight
    (fun i => originalSlopePolynomial P multiplier position center b D (((A + i.val : ℤ) : ℝ)))
    modulus reference retainedModulus
    (fun i => selectedSlopeOrder degree multiplier modulus reference retainedModulus i.val)
    (fun i => selectedSlopeBeta degree (P.coeff degree) multiplier position b D modulus reference retainedModulus i.val)
    (fun i => (selectedSlopeOrder_lt hdegree multiplier modulus reference retainedModulus i.val).trans_le hauxiliary)
    (fun i u => original_lowerTest_selected_degree P hdegree hP multiplier position center b D
      (((A + u.val : ℤ) : ℝ)) modulus reference retainedModulus i.val)
    (fun i u => original_lowerTest_selected_coefficient P hdegree hP multiplier position center b D
      (((A + u.val : ℤ) : ℝ)) modulus reference retainedModulus i.val)
    havoid hZ origin

end
end GelfondSarnak.Transfer.PolynomialRows
