module

public import GelfondSarnak.Transfer.PolynomialRows.OriginalReturns

@[expose] public section

/-! The exact selected-row heights pay the original-row return radius. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The unnormalized original error and its integer prefactor retain
thirty-seven full degree tolerance powers. -/
theorem original_return_error_power {Y : ℝ} (hY : 0 < Y) (degree : ℕ) (tau : ℝ) :
    Y ^ (3 * degree * tau) * (((degree : ℝ) + 1) * (3 : ℝ) ^ degree * Y ^ (-40 * degree * tau)) =
      (((degree : ℝ) + 1) * (3 : ℝ) ^ degree) * Y ^ (-37 * degree * tau) := by
  calc
    _ = (((degree : ℝ) + 1) * (3 : ℝ) ^ degree) * (Y ^ (3 * degree * tau) * Y ^ (-40 * degree * tau)) := by ring
    _ = _ := by rw [← Real.rpow_add hY]; congr 2; ring

/-- Paper: b:sp-move.
Both original reconstruction costs fit the advertised radius enlarged by
one power of `N`, uniformly in every possible original row order. -/
theorem eventually_original_return_budget {degree B : ℕ}
    (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ rowOrder : ℕ, rowOrder ≤ degree →
      (B : ℝ) * (Y ^ zeta) ^ (1 / 10 : ℝ) * (Y ^ zeta) ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) +
        Y ^ (3 * degree * tau) * (((degree : ℝ) + 1) * (3 : ℝ) ^ degree * Y ^ (-40 * degree * tau)) ≤
          (Y ^ zeta) ^ (-((weightH degree * rowOrder : ℕ) : ℝ) + 1) := by
  let constant := ((degree : ℝ) + 1) * (3 : ℝ) ^ degree
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hexp : -37 * (degree : ℝ) * tau < -tau := by nlinarith
  have hmargin := movement_error_scale_margin hdegree hB hzeta hsmall
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hzeta).eventually
      (eventually_const_mul_rpow_le (2 * (B : ℝ)) (by norm_num : (1 / 10 : ℝ) < 1)),
    eventually_const_mul_rpow_le (2 * constant) hexp] with Y hY hcoefficient herror
  intro rowOrder hrowOrder
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hNpos : 0 < Y ^ zeta := Real.rpow_pos_of_pos hYpos _
  have hrow : ((weightH degree * rowOrder : ℕ) : ℝ) ≤ ((weightH degree * degree : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left (weightH degree) hrowOrder
  have hscale : Y ^ (-tau) ≤ (Y ^ zeta) ^ (-((weightH degree * rowOrder : ℕ) : ℝ) + 1) := by
    rw [← Real.rpow_mul hYpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hY (by nlinarith)
  have herrorHalf :
      Y ^ (3 * degree * tau) * (((degree : ℝ) + 1) * (3 : ℝ) ^ degree * Y ^ (-40 * degree * tau)) ≤
        (Y ^ zeta) ^ (-((weightH degree * rowOrder : ℕ) : ℝ) + 1) / 2 := by
    rw [original_return_error_power hYpos]
    have hh : constant * Y ^ (-37 * (degree : ℝ) * tau) ≤ Y ^ (-tau) / 2 := by linarith
    exact hh.trans (div_le_div_of_nonneg_right hscale (by norm_num))
  have hreturnHalf : (B : ℝ) * (Y ^ zeta) ^ (1 / 10 : ℝ) *
      (Y ^ zeta) ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) ≤
        (Y ^ zeta) ^ (-((weightH degree * rowOrder : ℕ) : ℝ) + 1) / 2 := by
    rw [Real.rpow_one] at hcoefficient
    have hh : (B : ℝ) * (Y ^ zeta) ^ (1 / 10 : ℝ) ≤ (Y ^ zeta) / 2 := by linarith
    apply (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hNpos.le _)).trans
    apply le_of_eq
    calc
      _ = ((Y ^ zeta) ^ (-((weightH degree * rowOrder : ℕ) : ℝ)) * (Y ^ zeta) ^ (1 : ℝ)) / 2 := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hNpos]
  linarith

end
end GelfondSarnak.Transfer.PolynomialRows
