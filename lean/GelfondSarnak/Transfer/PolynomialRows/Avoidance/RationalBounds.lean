module

public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.RationalRows

@[expose] public section

/-! Small rational original combinations stay small after the exact selected-row substitution. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- A finite real weighted sum pays its original coefficient mass. -/
theorem real_weighted_sum_bound {κ : Type*} [Fintype κ]
    (q value : κ → ℝ) {H : ℝ} (hvalue : ∀ a, |value a| ≤ H) :
    |∑ a, q a * value a| ≤ (∑ a, |q a|) * H := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hvalue a) (abs_nonneg _)

/-- The actual rational surviving coefficient pays only the clearing
factor, original coefficient mass, and selected identity height. -/
theorem RowRepresentation.rationalCoefficient_bound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree R : ℕ) (q : κ → ℤ) (v : κ)
    {H : ℝ} (hheight : ∀ a, |(representation.coefficient a v : ℝ)| ≤ H) :
    |(representation.rationalCoefficient degree q v : ℝ) / R| ≤
      (rowClearingFactor degree representation.denominator : ℝ) * (∑ a, |(q a : ℝ) / R|) * H := by
  rw [representation.rationalCoefficient_div]
  have he : (∑ a, (rowClearingFactor degree representation.denominator : ℝ) * ((q a : ℝ) / R) *
      (representation.coefficient a v : ℝ)) =
      (rowClearingFactor degree representation.denominator : ℝ) *
        (∑ a, ((q a : ℝ) / R) * (representation.coefficient a v : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg (rowClearingFactor degree representation.denominator) : (0 : ℝ) ≤ _)]
  convert mul_le_mul_of_nonneg_left (real_weighted_sum_bound _ _ hheight)
    (Nat.cast_nonneg (rowClearingFactor degree representation.denominator)) using 1 <;> ring

/-- The actual rational error pays the same original coefficient mass,
without any restriction on the selected integer polynomial parts. -/
theorem RowRepresentation.rationalError_bound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree R : ℕ) (q : κ → ℤ) (n : ℤ)
    {E : ℝ} (herror : ∀ a, |(representation.error a).eval (n : ℝ)| ≤ E) :
    |representation.rationalError degree R q n| ≤
      (rowClearingFactor degree representation.denominator : ℝ) * (∑ a, |(q a : ℝ) / R|) * E := by
  rw [rationalError, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (rowClearingFactor degree representation.denominator) : (0 : ℝ) ≤ _)]
  convert mul_le_mul_of_nonneg_left (real_weighted_sum_bound _ _ herror)
    (Nat.cast_nonneg (rowClearingFactor degree representation.denominator)) using 1 <;> ring

/-- The exact paper denominator reserve also pays one full selected coefficient height. -/
theorem rowClearingFactor_height_bound {degree denominator : ℕ} (hdegree : 1 ≤ degree)
    {N : ℝ} (hN : 1 ≤ N) (hdenominator : (denominator : ℝ) ≤ N ^ (rowOmega degree ^ 4)) :
    (rowClearingFactor degree denominator : ℝ) * N ^ (rowOmega degree ^ 4) ≤ N ^ (rowOmega degree ^ 3) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  rw [rowClearingFactor, Nat.cast_pow]
  calc
    _ ≤ (N ^ (rowOmega degree ^ 4)) ^ (degree + 1) * N ^ (rowOmega degree ^ 4) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hdenominator _)
        (Real.rpow_nonneg hNpos.le _)
    _ = (N ^ (rowOmega degree ^ 4)) ^ (degree + 2) := by ring
    _ = N ^ (rowOmega degree ^ 4 * ((degree : ℝ) + 2)) := by
      rw [rpow_nat_power hNpos.le]
      push_cast
      rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (rowOmega_power_margin hdegree)

/-- The original clearing factor itself fits the enlarged denominator reserve. -/
theorem rowClearingFactor_bound {degree denominator : ℕ} (hdegree : 1 ≤ degree)
    {N : ℝ} (hN : 1 ≤ N) (hdenominator : (denominator : ℝ) ≤ N ^ (rowOmega degree ^ 4)) :
    (rowClearingFactor degree denominator : ℝ) ≤ N ^ (rowOmega degree ^ 3) := by
  have hH : 1 ≤ N ^ (rowOmega degree ^ 4) := Real.one_le_rpow hN (by positivity)
  apply le_trans ?_ (rowClearingFactor_height_bound hdegree hN hdenominator)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (rowClearingFactor degree denominator) : (0 : ℝ) ≤ _)

/-- The exact small rational coefficient mass remains uniformly below
`2N^(ω³-0.08)` after every selected original identity is substituted. -/
theorem RowRepresentation.rationalCoefficient_scale_bound {κ : Type*} [Fintype κ]
    {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) {degree : ℕ} (hdegree : 1 ≤ degree)
    (R : ℕ) (q : κ → ℤ) (v : κ) {N : ℝ} (hN : 1 ≤ N)
    (hheight : HeightBound representation (N ^ (rowOmega degree ^ 4)))
    (hq : (∑ a, |(q a : ℝ) / R|) ≤ 2 * N ^ (-(2 / 25 : ℝ))) :
    |(representation.rationalCoefficient degree q v : ℝ) / R| ≤ 2 * N ^ (rowOmega degree ^ 3 - 2 / 25) := by
  apply (representation.rationalCoefficient_bound degree R q v (fun a => hheight.2 a v)).trans
  calc
    _ = ((rowClearingFactor degree representation.denominator : ℝ) * N ^ (rowOmega degree ^ 4)) *
        (∑ a, |(q a : ℝ) / R|) := by ring
    _ ≤ N ^ (rowOmega degree ^ 3) * (2 * N ^ (-(2 / 25 : ℝ))) :=
      mul_le_mul (rowClearingFactor_height_bound hdegree hN hheight.1) hq
        (Finset.sum_nonneg (fun a _ => abs_nonneg _)) (Real.rpow_nonneg (zero_le_one.trans hN) _)
    _ = _ := by
      rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hN)]
      congr 2

end
end GelfondSarnak.Transfer.PolynomialRows
