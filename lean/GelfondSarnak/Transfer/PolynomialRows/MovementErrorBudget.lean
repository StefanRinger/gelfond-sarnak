module

public import GelfondSarnak.Transfer.PolynomialRows.MovementReturnBudget

@[expose] public section

/-! The original coefficient error leaves the other half of the relative coordinate movement budget.
-/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The exact common parameter hierarchy pays every original radius and three extra powers. -/
theorem movement_error_parameter_margin {degree B : ℕ} (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B) :
    weightH degree * degree + 3 ≤ weightK degree B := by
  have hp := weight_parameters_pos hdegree hB
  have hrad := weight_radius_margin hdegree hB
  have hB1 : 1 ≤ B := by omega
  have hsingle : weightH degree * degree ≤ weightH degree * degree * B := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (weightH degree * degree) hB1
  have hlength := (weight_length_margin hdegree hB).2
  have hmode : 12 * weightG degree B ≤ weightModePower degree B := by
    unfold weightModePower
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (12 * weightG degree B) (Nat.one_le_pow' degree 1)
  omega

/-- The paper's smallness condition compares the original error decay
with the smallest actual coordinate radius. -/
theorem movement_error_scale_margin {degree B : ℕ} (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {tau zeta : ℝ} (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    zeta * (((weightH degree * degree : ℕ) : ℝ) + 3) ≤ tau := by
  have hp := weight_parameters_pos hdegree hB
  have hK : (0 : ℝ) < weightK degree B := by exact_mod_cast hp.2.2.2.2.2
  have hsmall' : zeta ≤ tau / (weightK degree B : ℝ) := by simpa [weightK] using hsmall
  have hbudget := (le_div_iff₀ hK).mp hsmall'
  have hmargin : (((weightH degree * degree : ℕ) : ℝ) + 3) ≤ weightK degree B := by
    exact_mod_cast movement_error_parameter_margin hdegree hB
  exact (mul_le_mul_of_nonneg_left hmargin hzeta.le).trans hbudget

/-- The complete original derivative-error cost has exactly its advertised remaining exponent. -/
theorem movement_error_power {Y : ℝ} (hY : 0 < Y) (degree : ℕ) (tau : ℝ) :
    (degree : ℝ) * Y ^ (3 * degree * tau) * (Y ^ (3 * tau)) ^ degree *
      (((degree : ℝ) + 1) * (6 : ℝ) ^ degree * Y ^ (-40 * degree * tau)) =
        ((degree : ℝ) * ((degree : ℝ) + 1) * (6 : ℝ) ^ degree) * Y ^ (-34 * degree * tau) := by
  rw [rpow_nat_power hY.le]
  calc
    _ = ((degree : ℝ) * ((degree : ℝ) + 1) * (6 : ℝ) ^ degree) *
        (Y ^ (3 * degree * tau) * Y ^ (3 * tau * degree) * Y ^ (-40 * degree * tau)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hY, ← Real.rpow_add hY]
      congr 2
      ring

/-- Paper: b:sp-move.
All original polynomial errors, even after the whole cleared prefactor
and signed Taylor shift, cost at most half the required relative radius
error. The threshold is uniform in the actual original row order. -/
theorem eventually_movement_error_budget {degree B : ℕ}
    (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ rowOrder : ℕ, rowOrder ≤ degree →
      (degree : ℝ) * Y ^ (3 * degree * tau) * (Y ^ (3 * tau)) ^ degree *
        (((degree : ℝ) + 1) * (6 : ℝ) ^ degree * Y ^ (-40 * degree * tau)) ≤
          ((Y ^ zeta) ^ (-3 : ℝ) / 2) *
            (Y ^ zeta) ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) := by
  let constant := (degree : ℝ) * ((degree : ℝ) + 1) * (6 : ℝ) ^ degree
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hexp : -34 * (degree : ℝ) * tau < -tau := by nlinarith
  have hmargin := movement_error_scale_margin hdegree hB hzeta hsmall
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_const_mul_rpow_le (2 * constant) hexp]
    with Y hY hbudget
  intro rowOrder hrowOrder
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hNpos : 0 < Y ^ zeta := Real.rpow_pos_of_pos hYpos _
  have hrow : ((weightH degree * rowOrder : ℕ) : ℝ) ≤ ((weightH degree * degree : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left (weightH degree) hrowOrder
  have hsmallRow : zeta * (((weightH degree * rowOrder : ℕ) : ℝ) + 3) ≤ tau := by
    nlinarith
  have hscale : Y ^ (-tau) ≤
      (Y ^ zeta) ^ (-3 : ℝ) * (Y ^ zeta) ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_mul hYpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hY
    nlinarith
  rw [movement_error_power hYpos]
  have hhalf : constant * Y ^ (-34 * (degree : ℝ) * tau) ≤ Y ^ (-tau) / 2 := by linarith
  apply hhalf.trans
  convert div_le_div_of_nonneg_right hscale (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring

/-- Paper: b:sp-move.
The two independently proved parts sum to the complete `N^(-3)` movement
budget with the original row's exact radius. -/
theorem eventually_movement_budget {degree B : ℕ}
    (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ (R₀ rowOrder : ℕ), (R₀ : ℝ) ≤ Y ^ zeta → rowOrder ≤ degree →
      (B : ℝ) * (Y ^ zeta) ^ (1 / 10 : ℝ) *
        (∑ i ∈ Finset.range degree, shiftReturnDelta degree (Y ^ zeta) ((Y ^ zeta) ^ 2) R₀ rowOrder (i + 1)) +
      (degree : ℝ) * Y ^ (3 * degree * tau) * (Y ^ (3 * tau)) ^ degree *
        (((degree : ℝ) + 1) * (6 : ℝ) ^ degree * Y ^ (-40 * degree * tau)) ≤
          (Y ^ zeta) ^ (-3 : ℝ) * (Y ^ zeta) ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) := by
  filter_upwards [(tendsto_rpow_atTop hzeta).eventually (eventually_movement_return_budget degree B hdegree),
    eventually_movement_error_budget hdegree hB htau hzeta hsmall] with Y hreturns herror
  intro R₀ rowOrder hR₀ hrowOrder
  have hh := add_le_add (hreturns R₀ rowOrder hR₀) (herror rowOrder hrowOrder)
  convert hh using 1 <;> ring

end
end GelfondSarnak.Transfer.PolynomialRows
