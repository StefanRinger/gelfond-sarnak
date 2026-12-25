module

public import GelfondSarnak.Transfer.PolynomialRows.ErrorEvaluation

@[expose] public section

/-! A single common denominator clears every rational polynomial part at integer arguments. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Raising the common denominator preserves the exact rational scalar. -/
theorem denominator_power_raise {denominator j D : ℕ} (hdenominator : 1 ≤ denominator) (hj : j ≤ D) :
    ((denominator : ℝ) ^ D)⁻¹ * (denominator : ℝ) ^ (D - j) = ((denominator : ℝ) ^ j)⁻¹ := by
  have hd : (denominator : ℝ) ≠ 0 := by exact_mod_cast (show denominator ≠ 0 by omega)
  have hp : (denominator : ℝ) ^ D = (denominator : ℝ) ^ (D - j) * (denominator : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hp]
  field_simp

/-- Paper: b:sp-avoid.
Every rational integer-polynomial part has the same enlarged denominator
`b'`, with an explicitly constructed integer numerator polynomial. -/
theorem integerPart_common_denominator (J : ℤ[X]) {denominator j D : ℕ}
    (hdenominator : 1 ≤ denominator) (hj : j ≤ D) :
    C (((denominator : ℝ) ^ j)⁻¹) * J.map (Int.castRingHom ℝ) =
      C (((denominator : ℝ) ^ D)⁻¹) *
        (C ((denominator : ℤ) ^ (D - j)) * J).map (Int.castRingHom ℝ) := by
  rw [Polynomial.map_mul, Polynomial.map_C]
  simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_natCast]
  rw [← mul_assoc, ← C_mul, denominator_power_raise hdenominator hj]

/-- Evaluating a mapped integer polynomial at an integer retains its exact integer value. -/
theorem integer_polynomial_eval_cast (J : ℤ[X]) (n : ℤ) :
    (J.map (Int.castRingHom ℝ)).eval (n : ℝ) = ((J.eval n : ℤ) : ℝ) := by
  simpa only [Int.coe_castRingHom] using eval_map_apply (p := J) (Int.castRingHom ℝ) n

/-- Paper: b:sp-avoid.
Every multiple of the common denominator kills the full rational
integer-polynomial contribution modulo one at the original integers. -/
theorem rational_integerPart_circleNorm_zero (J : ℤ[X]) {denominator multiplier : ℕ}
    (hdenominator : 1 ≤ denominator) (hdiv : denominator ∣ multiplier) (n : ℤ) :
    circleNorm ((multiplier : ℝ) * (C ((denominator : ℝ)⁻¹) * J.map (Int.castRingHom ℝ)).eval (n : ℝ)) = 0 := by
  obtain ⟨k, rfl⟩ := hdiv
  have hd : (denominator : ℝ) ≠ 0 := by exact_mod_cast (show denominator ≠ 0 by omega)
  rw [eval_mul, eval_C, integer_polynomial_eval_cast, Nat.cast_mul]
  have he : (denominator : ℝ) * k * ((denominator : ℝ)⁻¹ * ((J.eval n : ℤ) : ℝ)) =
      (((k : ℤ) * J.eval n : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [he, circleNorm_intCast]

end
end GelfondSarnak.Transfer.PolynomialRows
