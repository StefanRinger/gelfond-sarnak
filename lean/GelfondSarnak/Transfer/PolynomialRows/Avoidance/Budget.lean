module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.RationalBounds

@[expose] public section

/-! The exact scale hierarchy pays every rational avoidance denominator and accumulated error. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- The actual original nonresonance range contains the enlarged avoidance coefficients. -/
theorem avoidance_frequency_margin {degree B : ℕ} (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B) :
    50 * weightG degree B + 3 ≤ weightF degree B := by
  have hp := weight_parameters_pos hdegree hB
  have hB1 : 1 ≤ B := by omega
  have hpower : 1 ≤ 2 ^ degree := Nat.one_le_pow' degree 1
  have hJ : 1000 * weightG degree B ≤ weightJ degree B := by
    unfold weightJ
    norm_num only [Nat.reducePow]
    nlinarith [Nat.mul_le_mul_left (1000 * weightG degree B) hpower]
  unfold weightF
  nlinarith [Nat.mul_le_mul_right (weightJ degree B) hB1]

/-- The exact paper scale choice leaves a hundredfold tolerance reserve. -/
theorem avoidance_scale_margin {degree B : ℕ} (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {tau zeta : ℝ} (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) : 100 * zeta ≤ tau := by
  have hh := shift_scale_margin hdegree hB hzeta hsmall
  have hC : (0 : ℝ) ≤ weightC degree := Nat.cast_nonneg _
  nlinarith

/-- The complete error allowed after multiplying one failed avoidance test
and substituting its original integer row combination. -/
def scalarAvoidanceError (degree : ℕ) (Y tau zeta : ℝ) : ℝ :=
  Y ^ zeta * Y ^ (-(3 * tau / 2)) + Y ^ (-30 * degree * tau)

/-- Paper: b:sp-scalar, b:sp-avoid.
The original scale hierarchy absorbs the rational denominator, the
accumulated substitution errors, and every enlarged integer frequency.
Both comparison inequalities are strict, as required by nonresonance. -/
theorem eventually_scalar_avoidance_budget {degree B : ℕ}
    (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {tau zeta : ℝ} (htau : 0 < tau) (hzeta : 0 < zeta)
    (hsmall : zeta ≤ tau / (1000 * B * weightF degree B)) :
    ∀ᶠ Y : ℝ in atTop, ∀ R : ℕ, (R : ℝ) ≤ Y ^ zeta →
      (R : ℝ) * (scalarAvoidanceError degree Y tau zeta + Y ^ (-30 * degree * tau)) < Y ^ (-tau) ∧
      scalarAvoidanceError degree Y tau zeta < (Y ^ zeta) ^ (-2 : ℝ) ∧
      (R : ℝ) * ((Y ^ zeta) ^ (50 * (weightG degree B : ℝ)) + 1) ≤
        (Y ^ zeta) ^ (weightF degree B : ℝ) := by
  have hreserve := avoidance_scale_margin hdegree hB hzeta hsmall
  have hd : (1 : ℝ) ≤ degree := by exact_mod_cast hdegree
  have hfrequency : 50 * (weightG degree B : ℝ) + 1 < weightF degree B := by
    have hh : 50 * (weightG degree B : ℝ) + 3 ≤ weightF degree B := by exact_mod_cast avoidance_frequency_margin hdegree hB
    linarith
  have he1 : 2 * zeta - 3 * tau / 2 < -tau := by linarith
  have he2 : zeta - 30 * degree * tau < -tau := by nlinarith
  have he3 : zeta - 3 * tau / 2 < -2 * zeta := by linarith
  have he4 : -30 * (degree : ℝ) * tau < -2 * zeta := by nlinarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le 4 he1, eventually_const_mul_rpow_le 8 he2,
    eventually_const_mul_rpow_le 4 he3, eventually_const_mul_rpow_le 4 he4,
    (tendsto_rpow_atTop hzeta).eventually (eventually_const_mul_rpow_le 2 hfrequency)]
    with Y hY h1 h2 h3 h4 hfrequencyY
  intro R hR
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hNpos : 0 < Y ^ zeta := Real.rpow_pos_of_pos hYpos _
  have hN : 1 ≤ Y ^ zeta := Real.one_le_rpow hY hzeta.le
  have hgap : 0 < Y ^ (-tau) := Real.rpow_pos_of_pos hYpos _
  have hscalar : 0 < Y ^ (-2 * zeta) := Real.rpow_pos_of_pos hYpos _
  constructor
  · have hh : (R : ℝ) * (scalarAvoidanceError degree Y tau zeta + Y ^ (-30 * degree * tau)) ≤
        Y ^ (2 * zeta - 3 * tau / 2) + 2 * Y ^ (zeta - 30 * degree * tau) := by
      calc
        _ ≤ Y ^ zeta * (scalarAvoidanceError degree Y tau zeta + Y ^ (-30 * degree * tau)) :=
          mul_le_mul_of_nonneg_right hR (by unfold scalarAvoidanceError; positivity)
        _ = _ := by
          unfold scalarAvoidanceError
          rw [mul_add, mul_add, ← mul_assoc, ← Real.rpow_add hYpos, ← Real.rpow_add hYpos, ← Real.rpow_add hYpos]
          ring_nf
      
    linarith
  constructor
  · unfold scalarAvoidanceError
    rw [← Real.rpow_add hYpos, ← Real.rpow_mul hYpos.le]
    have he : zeta * (-2 : ℝ) = -2 * zeta := by ring
    rw [he, show zeta + -(3 * tau / 2) = zeta - 3 * tau / 2 by ring]
    linarith
  · have hOne : 1 ≤ (Y ^ zeta) ^ (50 * (weightG degree B : ℝ)) := Real.one_le_rpow hN (by positivity)
    calc
      _ ≤ Y ^ zeta * (2 * (Y ^ zeta) ^ (50 * (weightG degree B : ℝ))) :=
        mul_le_mul hR (by linarith) (by positivity) hNpos.le
      _ = 2 * (Y ^ zeta) ^ (50 * (weightG degree B : ℝ) + 1) := by
        rw [Real.rpow_add hNpos, Real.rpow_one]
        ring
      _ ≤ _ := hfrequencyY

/-- Clearing a small rational perturbation respects the original finite frequency range. -/
theorem rational_frequency_height {R : ℕ} (hR : 1 ≤ R) (c a : ℤ) {C H : ℝ}
    (hc : |(c : ℝ)| ≤ C) (ha : |(a : ℝ) / R| ≤ 1) (hbudget : (R : ℝ) * (C + 1) ≤ H) :
    |(((R : ℤ) * c + a : ℤ) : ℝ)| ≤ H := by
  have hRne : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have he : (((R : ℤ) * c + a : ℤ) : ℝ) = (R : ℝ) * ((c : ℝ) + (a : ℝ) / R) := by push_cast; field_simp
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hc ha)) (Nat.cast_nonneg R)).trans hbudget

end
end GelfondSarnak.Transfer.PolynomialRows
