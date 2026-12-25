import GelfondSarnak.Differencing.Polynomial

/-!
# Exact mixed polynomial differencing for the higher Type-II argument

The row differences annihilate every lower coefficient of `P(m*n)`.
The remaining column differences give an actual linear phase. This file
proves only this algebraic identity; the alternating norm inequalities
and their cutoff counting are treated in `PolynomialMixedGeometric.lean` and
`PolynomialMixedCutoff.lean`.
-/

set_option autoImplicit false
open scoped BigOperators
open Polynomial

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:classical-prime-minor-leading. Taking as many polynomial
differences as the degree bound leaves the exact constant coefficient. -/
theorem drawPolynomial_constant {B degree : ℕ} (draw : DrawSamples B degree)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ degree) :
    drawPolynomial draw polynomial =
      C ((-1 : ℝ) ^ degree * (degree.factorial : ℝ) * polynomial.coeff degree *
        ∏ i : Fin degree, (drawVector draw i : ℝ)) := by
  have hbound := natDegree_drawPolynomial_le draw polynomial
    (d := 0) (by simpa only [zero_add] using hdegree)
  have hcoefficient := coeff_drawPolynomial_top draw polynomial
    (d := 0) (by simpa only [zero_add] using hdegree)
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at hcoefficient
  rw [eq_C_of_natDegree_le_zero hbound, hcoefficient]

/-- Paper: a:classical-prime-minor-leading. Dilation of the polynomial
variable preserves a degree upper bound, including a zero multiplier. -/
theorem natDegree_dilated_polynomial_le (polynomial : Polynomial ℝ)
    (multiplier : ℝ) (degree : ℕ) (hdegree : polynomial.natDegree ≤ degree) :
    (polynomial.comp (C multiplier * X)).natDegree ≤ degree := by
  apply natDegree_comp_le.trans
  have hlinear : (C multiplier * X).natDegree ≤ 1 := by
    simpa only [natDegree_X] using (natDegree_C_mul_le multiplier (X : Polynomial ℝ))
  calc
    _ ≤ polynomial.natDegree * 1 := Nat.mul_le_mul_left _ hlinear
    _ ≤ degree := by simpa only [mul_one] using hdegree

/-- Paper: a:classical-prime-minor-leading. All row differences of
`P(m*n)` leave only its highest coefficient and the exact product of
increments; the assertion holds at every real column value. -/
theorem drawPolynomial_product_eval {B degree : ℕ} (draw : DrawSamples B degree)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ degree)
    (row column : ℝ) :
    (drawPolynomial draw (polynomial.comp (C column * X))).eval row =
      (-1 : ℝ) ^ degree * (degree.factorial : ℝ) * polynomial.coeff degree *
        (∏ i : Fin degree, (drawVector draw i : ℝ)) * column ^ degree := by
  rw [drawPolynomial_constant draw _
    (natDegree_dilated_polynomial_le polynomial column degree hdegree)]
  simp only [eval_C, comp_C_mul_X_coeff]
  ring

/-- Paper: a:classical-prime-minor-leading. The genuine multiplicative
row cube of the product phase equals the computed pure column monomial. -/
theorem drawCube_product_phase {B degree : ℕ} (draw : DrawSamples B degree)
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ degree)
    (row column : ℤ) :
    drawCube draw (fun m : ℤ => e (polynomial.eval ((m : ℝ) * (column : ℝ)))) row =
      e ((-1 : ℝ) ^ degree * (degree.factorial : ℝ) * polynomial.coeff degree *
        (∏ i : Fin degree, (drawVector draw i : ℝ)) * (column : ℝ) ^ degree) := by
  have hfunction : (fun m : ℤ => e (polynomial.eval ((m : ℝ) * (column : ℝ)))) =
      fun m : ℤ => e ((polynomial.comp (C (column : ℝ) * X)).eval (m : ℝ)) := by
    funext m
    simp only [eval_comp, eval_mul, eval_C, eval_X, mul_comm (column : ℝ) (m : ℝ)]
  rw [hfunction, drawCube_polynomial, drawPolynomial_product_eval draw polynomial hdegree]

/-- The actual column polynomial left after all row differences. -/
def productRowDifferencePolynomial {B degree : ℕ} (draw : DrawSamples B degree)
    (polynomial : Polynomial ℝ) : Polynomial ℝ :=
  C ((-1 : ℝ) ^ degree * (degree.factorial : ℝ) * polynomial.coeff degree *
    ∏ i : Fin degree, (drawVector draw i : ℝ)) * X ^ degree

/-- Paper: a:classical-prime-minor-leading. After `degree` row and
`degree-1` column differences the product phase is exactly linear, with
factorial-square slope and the original independent increment products.
The signs correspond to the convention `P - translate P` of `Differencing/Polynomial.lean`. -/
theorem mixed_drawCube_product_phase {B D degree : ℕ} (hdegreePos : 1 ≤ degree)
    (rowDraw : DrawSamples B degree) (columnDraw : DrawSamples D (degree - 1))
    (polynomial : Polynomial ℝ) (hdegree : polynomial.natDegree ≤ degree)
    (row column : ℤ) :
    drawCube columnDraw (fun n : ℤ =>
      drawCube rowDraw (fun m : ℤ => e (polynomial.eval ((m : ℝ) * (n : ℝ)))) row) column =
      e (((-1 : ℝ) ^ (degree - 1) * (-1 : ℝ) ^ degree *
          (degree.factorial : ℝ) ^ 2 * polynomial.coeff degree *
          (∏ i : Fin degree, (drawVector rowDraw i : ℝ)) *
          (∏ j : Fin (degree - 1), (drawVector columnDraw j : ℝ))) * (column : ℝ) +
        (drawPolynomial columnDraw (productRowDifferencePolynomial rowDraw polynomial)).coeff 0) := by
  let remaining := productRowDifferencePolynomial rowDraw polynomial
  have hfunction : (fun n : ℤ =>
      drawCube rowDraw (fun m : ℤ => e (polynomial.eval ((m : ℝ) * (n : ℝ)))) row) =
      fun n : ℤ => e (remaining.eval (n : ℝ)) := by
    funext n
    rw [drawCube_product_phase rowDraw polynomial hdegree]
    simp only [remaining, productRowDifferencePolynomial, eval_mul, eval_C, eval_pow, eval_X]
  have hremaining : remaining.natDegree ≤ (degree - 1) + 1 := by
    have hbound := natDegree_C_mul_le
      ((-1 : ℝ) ^ degree * (degree.factorial : ℝ) * polynomial.coeff degree *
        ∏ i : Fin degree, (drawVector rowDraw i : ℝ)) ((X : Polynomial ℝ) ^ degree)
    simp only [natDegree_X_pow] at hbound
    change remaining.natDegree ≤ degree at hbound
    omega
  rw [hfunction, drawCube_polynomial]
  conv_lhs => rw [drawPolynomial_linear columnDraw remaining hremaining]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  congr 1
  have hdegreeEq : degree - 1 + 1 = degree := by omega
  rw [hdegreeEq]
  simp only [remaining, productRowDifferencePolynomial, coeff_C_mul_X_pow, ite_true]
  ring

end
end GelfondSarnak.GRH
