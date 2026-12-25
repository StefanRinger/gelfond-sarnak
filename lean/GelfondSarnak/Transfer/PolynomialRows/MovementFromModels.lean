module

public import GelfondSarnak.Transfer.PolynomialRows.MovementErrorBudget

@[expose] public section

/-! The exact normalized coordinate movement follows from the actual original derivative models. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-move.
The original higher-row returns and coefficient-error models give the
full relative movement bound for every required constraint. The threshold
precedes all rows, integer prefactors, original positions and support data. -/
theorem eventually_normalized_coordinate_movement {κ : Type*} [Fintype κ]
    (degree B : ℕ) (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    (hcard : Fintype.card κ ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (denominator : ℕ) (hdenominator : 1 ≤ denominator) (v : κ),
        (rows v).natDegree ≤ degree → order v ≤ degree →
      ∀ model : (i : Fin degree) → DerivativeExpansion rows order active degree denominator v (i.val + 1),
      ∀ (linear d M R₀ k : ℕ), 1 ≤ k → k ≤ order v → 1 ≤ R₀ → 1 ≤ M →
        constraintDenominator degree denominator ∣ linear →
        M * constraintDenominator degree denominator ∣ d ^ 2 → linear * M = R₀ * d →
      ∀ n x t : ℤ,
        (R₀ : ℝ) ≤ Y ^ zeta →
        (constraintPrefactor linear d M k : ℝ) ≤ Y ^ (3 * degree * tau) →
        |(x : ℝ)| ≤ (Y ^ zeta) ^ 2 → |(t : ℝ)| ≤ (Y ^ zeta) ^ 2 →
        |((x + (d : ℤ) * t : ℤ) : ℝ)| ≤ Y ^ (3 * tau) →
        (∀ i a, |((model i).coefficient a : ℝ)| ≤ (Y ^ zeta) ^ (1 / 10 : ℝ)) →
        (∀ i, |(model i).error.eval (n : ℝ)| ≤
          ((degree : ℝ) + 1) * (6 : ℝ) ^ degree * Y ^ (-40 * degree * tau)) →
        ConstraintReturns (fun a : active => order a) linear d M
          (fun a : active => (normalizedRow rows order denominator a).eval (n : ℝ))
          (fun a : active => (Y ^ zeta) ^ (-((weightH degree * order a : ℕ) : ℝ))) →
        circleNorm ((constraintPrefactor linear d M k : ℝ) *
          ((normalizedRow rows order denominator v).eval ((n : ℝ) + (x + (d : ℤ) * t : ℤ)) -
            (normalizedRow rows order denominator v).eval (n : ℝ))) ≤
          (Y ^ zeta) ^ (-3 : ℝ) * (Y ^ zeta) ^ (-((weightH degree * order v : ℕ) : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_movement_budget hdegree hB htau hzeta hsmall]
    with Y hY hbudget
  intro rows order active denominator hdenominator v hrows horder model linear d M R₀ k hk hkOrder hR₀ hM hlinear hsquare hrelation
    n x t hR₀Height hprefactor hx ht hw hcoefficient herror returns
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have hNpos : 0 < Y ^ zeta := Real.rpow_pos_of_pos hYpos _
  have hchange := constraint_coordinate_change_estimate rows order active degree denominator hdenominator v hrows model
    linear d M R₀ k hk hkOrder hR₀ hM hlinear hsquare hrelation n x t hN (by positivity)
    (Real.rpow_nonneg hNpos.le _) (by positivity)
    (Real.one_le_rpow hY (by positivity : 0 ≤ 3 * tau)) (Real.rpow_nonneg hYpos.le _)
    hprefactor hx ht hw hcoefficient herror returns
  apply hchange.trans
  apply le_trans ?_ (hbudget R₀ (order v) hR₀Height horder)
  apply add_le_add ?_ le_rfl
  have hcardR : (Fintype.card κ : ℝ) ≤ B := by exact_mod_cast hcard
  have hsum : 0 ≤ ∑ i ∈ Finset.range degree,
      shiftReturnDelta degree (Y ^ zeta) ((Y ^ zeta) ^ 2) R₀ (order v) (i + 1) := by
    apply Finset.sum_nonneg
    intro i hi
    unfold shiftReturnDelta
    positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcardR (Real.rpow_nonneg hNpos.le _)) hsum

end
end GelfondSarnak.Transfer.PolynomialRows
