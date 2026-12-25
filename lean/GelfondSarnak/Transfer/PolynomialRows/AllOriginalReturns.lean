module

public import GelfondSarnak.Transfer.PolynomialRows.OriginalReturnBudget

@[expose] public section

/-! Genuine selected-row weight support implies all original polynomial return constraints. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-move.
Every original row, including every removed row, satisfies every required
constraint on the support of the genuine selected-row weight. The exact
radius is `N^(-H₀ j_a+1)` and all prefactor and reconstruction costs have
been discharged from the original selected-row height assumptions. -/
theorem eventually_all_original_returns {κ : Type*} [Fintype κ]
    (degree B : ℕ) (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    (hcard : Fintype.card κ ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (horderPos : ∀ a, 1 ≤ order a) (horder : ∀ a, order a ≤ degree)
        (active : Finset κ) (representation : RowRepresentation rows order active),
        RepresentationControl representation degree Y ((Y ^ zeta) ^ (rowOmega degree ^ 4))
          (Y ^ (-40 * degree * tau)) →
      ∀ (D M u : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M), 1 ≤ u →
      ∀ hMD : M ∣ D ^ 2,
        (D : ℝ) ≤ (Y ^ zeta) ^ ((weightC degree : ℝ) + 1) →
        (u : ℝ) ≤ Y ^ (2 * tau) →
      ∀ n : ℤ, Y / 2 ≤ (n : ℝ) → (n : ℝ) ≤ 3 * Y →
      let order' : active → ℕ := fun a => order a
      let data := constraintCoordinates order' degree representation.denominator D M
        representation.denominator_pos hD hM (fun a => horder a) hMD
      let radius := constraintRadius order' degree (Y ^ zeta)
      let b := constraintDenominator degree representation.denominator
      let d := b * D * u
      data.weight radius (fun a => (rows a).eval (n : ℝ)) (fun _ => 0) u ≠ 0 →
      ∀ (a : κ) (k : ℕ), 1 ≤ k → k ≤ order a →
        circleNorm ((constraintPrefactor (b * u) d M k : ℝ) * (rows a).eval (n : ℝ)) ≤
          (Y ^ zeta) ^ (-((weightH degree * order a : ℕ) : ℝ) + 1) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_original_return_budget hdegree hB htau hzeta hsmall,
    (tendsto_rpow_atTop hzeta).eventually (eventually_normalized_coefficient_bound degree hdegree),
    eventually_polynomial_shift_sizes degree B hdegree hB htau hzeta hsmall]
    with Y hY hbudget hcoefficient hsizes
  intro rows order horderPos horder active representation control D M u hD hM hu hMD hDHeight huHeight n hnLow hnHigh
  dsimp only
  intro hsupport a k hk hka
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hNpos : 0 < Y ^ zeta := Real.rpow_pos_of_pos hYpos _
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have returns := constraint_polynomial_weight_support (fun a : active => rows a) (fun a : active => order a)
    degree representation.denominator D M representation.denominator_pos hD hM (fun a => horderPos a)
    (fun a => horder a) hMD hNpos n u hsupport
  have hcoeff (v : κ) : |(rescaledCoefficient representation.denominator 0 (order v)
      (representation.coefficient a v) : ℝ)| ≤ (Y ^ zeta) ^ (1 / 10 : ℝ) := by
    simpa using hcoefficient representation.denominator 0 (order v) (representation.coefficient a v) 1
      control.height.1 (control.height.2 a v) (horder v) (Nat.one_le_pow _ _ (by omega))
  have hh := original_return_bound representation degree a (horderPos a) hk hka hM (dvd_mul_right _ _)
    (constraint_shift_square_dvd _ D M u hMD) n hN (Real.rpow_nonneg hNpos.le _) hcoeff returns
  apply hh.trans
  apply le_trans ?_ (hbudget (order a) (horder a))
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.rpow_nonneg hNpos.le _)
  · have hsize := hsizes representation.denominator D M u representation.denominator_pos hD hu control.height.1
      hDHeight huHeight 0 0 (by simp; positivity) (by simp; positivity)
    exact mul_le_mul (hsize.2.2 k (hka.trans (horder a)))
      (control.error_eval_le hYpos (Real.rpow_nonneg hYpos.le _) a ⟨hnLow, hnHigh⟩)
      (abs_nonneg _) (Real.rpow_nonneg hYpos.le _)

end
end GelfondSarnak.Transfer.PolynomialRows
