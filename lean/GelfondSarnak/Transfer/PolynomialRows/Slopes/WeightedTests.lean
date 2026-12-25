module

public import GelfondSarnak.Transfer.PolynomialRows.Slopes.CommonLaw
public import GelfondSarnak.Transfer.PolynomialRows.Slopes.LocalTests

@[expose] public section

/-! The actual constraint law supplies all original lower slope tests
simultaneously. No separate leading-coefficient distribution is assumed. -/
set_option autoImplicit false
open scoped BigOperators
universe v
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters Drawing TestGeometry

/-- Paper: b:sp-avoid, b:sp-pol, b:sp-marg, b:sp-mix, b:mb-slopeleading.
One actual original product-weight law supplies the entire concrete lower
test family and its original joint exceptional event. The leading phases
are checked through their exact `u*beta` identities and genuine original
linear-avoidance tests, not through an assumed discrepancy conclusion.
All polynomial lower coefficients, interval origins, moduli and finite
label sets are uniform after the scale threshold. -/
theorem eventually_actual_weighted_lower_test_event {κ : Type*} [Fintype κ]
    (order : κ → ℕ) (degree B : ℕ) (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    (horderPos : ∀ a, 1 ≤ order a) (horder : ∀ a, order a ≤ degree)
    (hcount : ∑ a, order a ≤ B) {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ (denominator D M : ℕ)
      (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M) (hMD : M ∣ D ^ 2),
      (denominator : ℝ) ≤ (Y ^ zeta) ^ (rowOmega degree ^ 4) →
      (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) →
      ∀ value : κ → ℝ,
        RowNonresonance value ((Y ^ zeta) ^ (weightF degree B : ℝ)) (Y ^ (-tau)) →
      ∀ (target : ConstraintLabel order → ℝ) (A : ℤ),
        let U := ⌊Y ^ (2 * tau)⌋₊
        let data := constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD
        let radius := constraintRadius order degree (Y ^ zeta)
        let weight := data.weight radius value target
        ∃ law : FiniteLaw (Fin U),
          (∀ i, law.weight i = weight (A + i.val) / ∑ j : Fin U, weight (A + j.val)) ∧
          ∀ (Label : Type v) [Fintype Label] (H Q : ℕ),
            2 ≤ Q → (Q : ℝ) ≤ (Y ^ zeta) ^ (rowOmega degree ^ 4) →
          ∀ (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop),
            (∀ label, lowerHeight label ≤ H) →
          ∀ (slope : Fin U → Label → ℝ[X]) (modulus : Label → ℕ → ℝ)
            (reference : Label) (retainedModulus : ℝ)
            (phaseOrder : (lowerTestFamily H Q lowerHeight near) → ℕ)
            (beta : (lowerTestFamily H Q lowerHeight near) → ℝ),
            (∀ a, phaseOrder a < degree) →
            (∀ a i, (lowerTestPolynomial (slope i) modulus reference retainedModulus a.val).natDegree ≤ phaseOrder a) →
            (∀ a i, (lowerTestPolynomial (slope i) modulus reference retainedModulus a.val).coeff (phaseOrder a) =
              beta a * ((A + i.val : ℤ) : ℝ)) →
            (∀ a, ∀ z : ℤ, z ≠ 0 → |(z : ℝ)| ≤ (Y ^ zeta) ^ (10 * rowOmega degree) →
              LinearRowAvoidance value (fun b => linearConstraintMultiplier degree denominator (order b))
                ((Y ^ zeta) ^ (40 * (weightG degree B : ℝ))) ((z : ℝ) * beta a)
                (Y ^ (-(3 * tau / 2)))) →
          ∀ (hZ : 0 < ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊) (origin : ℤ),
            letI : NeZero ⌊(Y ^ zeta) ^ (2 : ℝ)⌋₊ := ⟨hZ.ne'⟩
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
  filter_upwards [eventually_actual_constraint_law order degree B hdegree hB horderPos horder hcount
      htau hzeta hsmall,
    (tendsto_rpow_atTop hzeta).eventually (eventually_actual_lower_test_event (degree := degree) hdegree)]
    with Y hlaw htests
  intro denominator D M hdenominator hD hM hMD hdenominatorHeight hDHeight value tests target A
  obtain ⟨law, hweight, hdiscrepancy⟩ := hlaw denominator D M hdenominator hD hM hMD
    hdenominatorHeight hDHeight value tests target A
  refine ⟨law, hweight, ?_⟩
  intro Label _ H Q hQ hQheight lowerHeight near hheight slope modulus reference retainedModulus
    phaseOrder beta hphaseOrder hphase hleading havoid hZ origin
  have result := htests _ Label H Q hQ hQheight lowerHeight near hheight law slope modulus reference retainedModulus
    phaseOrder hphaseOrder hphase (by
      intro a m hm hmHeight I
      have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hmabs : |((m : ℤ) : ℝ)| ≤ (Y ^ zeta) ^ rowOmega degree := by
        simpa only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ m from Nat.cast_nonneg m)] using hmHeight
      have hd := hdiscrepancy (beta a) (havoid a) (m : ℤ) hmz hmabs I
      simp only [hleading, Int.cast_natCast, mul_assoc] at hd ⊢
      exact hd) hZ origin
  constructor
  · convert result.1 using 1
    congr 1
    funext p
    split_ifs <;> rfl
  · exact result.2

end
end GelfondSarnak.Transfer.PolynomialRows
