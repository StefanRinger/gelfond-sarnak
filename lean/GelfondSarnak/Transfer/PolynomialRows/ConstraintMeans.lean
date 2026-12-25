module

public import GelfondSarnak.Transfer.PolynomialRows.ConstraintBounds

@[expose] public section

/-! The exact polynomial constraint weights instantiate the completed common mean and twist
estimates. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The first coordinate multiplier is exactly the original linear multiplier. -/
theorem constraintCoordinates_linear {κ : Type*} (order : κ → ℕ)
    (degree denominator D M : ℕ) (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horder : ∀ a, order a ≤ degree) (hMD : M ∣ D ^ 2) (a : ConstraintLabel order)
    (ha : (constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD).order a = 1) :
    (constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD).multiplier a =
      linearConstraintMultiplier degree denominator (order a.1) := by
  have hh : a.2.val = 0 := by change a.2.val + 1 = 1 at ha; omega
  simp [constraintCoordinates, hh]

/-- Paper: b:sp-avoid, b:sp-adm.
The actual polynomial-transfer weight and its doubled-radius companion
have mean one at every original admissible point. All discrete multiplier
and radius hypotheses are discharged for the stated row-height inputs. -/
theorem eventually_paper_constraint_means {κ : Type*} [Fintype κ]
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
      ∀ target : ConstraintLabel order → ℝ, ∀ A : ℤ,
        let data := constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD
        let radius := constraintRadius order degree (Y ^ zeta)
        ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊ (fun u => (data.weight radius value target u : ℂ)) - 1‖ ≤
          2 * (Y ^ zeta) ^ (-(10 * (weightG degree B : ℝ))) ∧
        ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊
          (fun u => (data.weight (fun i => 2 * radius i) value target u : ℂ)) - 1‖ ≤
          2 * (Y ^ zeta) ^ (-(10 * (weightG degree B : ℝ))) := by
  have hcard : Fintype.card (ConstraintLabel order) ≤ B := (constraintLabel_card order).trans_le hcount
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_paper_weight_means (κ := κ) hdegree hB hcard htau hzeta hsmall,
    (tendsto_rpow_atTop hzeta).eventually (eventually_constraintRadius_quarter order degree hdegree horderPos)]
    with Y hY hmean hquarter
  intro denominator D M hdenominator hD hM hMD hdenominatorHeight hDHeight value tests target A
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  exact hmean (constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD)
    (constraintCoordinates_order order degree denominator D M hdenominator hD hM horder hMD)
    (constraintCoordinates_multiplier_bound order degree denominator D M hdegree hdenominator hD hM horder hMD hN hdenominatorHeight hDHeight)
    (constraintRadius order degree (Y ^ zeta)) (constraintRadius_lower order degree hN horder)
    hquarter value tests target A

/-- Paper: b:sp-lin, b:sp-avoid. The same actual constraint weight has the required twisted mean
whenever the original linear-avoidance tests hold, with no change of marginal law. -/
theorem eventually_paper_constraint_twisted_mean {κ : Type*} [Fintype κ]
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
      ∀ twist : ℝ,
        LinearRowAvoidance value (fun a => linearConstraintMultiplier degree denominator (order a))
          (⌊(Y ^ zeta) ^ (40 * weightG degree B : ℝ)⌋₊ : ℝ) twist (Y ^ (-(3 * tau / 2))) →
      ∀ target : ConstraintLabel order → ℝ, ∀ A : ℤ,
        let data := constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD
        let radius := constraintRadius order degree (Y ^ zeta)
        ‖intervalMean A ⌊Y ^ (2 * tau)⌋₊
          (fun u => (data.weight radius value target u : ℂ) * e (twist * u))‖ ≤
          2 * (Y ^ zeta) ^ (-(10 * (weightG degree B : ℝ))) := by
  have hcard : Fintype.card (ConstraintLabel order) ≤ B := (constraintLabel_card order).trans_le hcount
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_paper_weight_twisted_mean (κ := κ) hdegree hB hcard htau hzeta hsmall,
    (tendsto_rpow_atTop hzeta).eventually (eventually_constraintRadius_quarter order degree hdegree horderPos)]
    with Y hY hmean hquarter
  intro denominator D M hdenominator hD hM hMD hdenominatorHeight hDHeight value tests twist avoid target A
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  exact hmean (constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD)
    (constraintCoordinates_order order degree denominator D M hdenominator hD hM horder hMD)
    (constraintCoordinates_multiplier_bound order degree denominator D M hdegree hdenominator hD hM horder hMD hN hdenominatorHeight hDHeight)
    (constraintRadius order degree (Y ^ zeta)) (constraintRadius_lower order degree hN horder)
    hquarter value tests (fun a => linearConstraintMultiplier degree denominator (order a))
    (constraintCoordinates_linear order degree denominator D M hdenominator hD hM horder hMD)
    twist avoid target A

end
end GelfondSarnak.Transfer.PolynomialRows
