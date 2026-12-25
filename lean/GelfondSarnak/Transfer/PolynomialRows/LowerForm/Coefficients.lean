module

public import GelfondSarnak.Transfer.PolynomialRows.LowerForm.PowerDifferences

@[expose] public section

/-! All coefficients of the actual local affine difference are close to the modulus lattice. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- Integer multiplication pays only its actual real absolute coefficient. -/
theorem integer_phase_bound (q : ℤ) (x : ℝ) {C delta : ℝ}
    (hC : 0 ≤ C) (hq : |(q : ℝ)| ≤ C) (hx : circleNorm x ≤ delta) :
    circleNorm ((q : ℝ) * x) ≤ C * delta := by
  have hh : circleNorm ((q : ℝ) * x) ≤ |(q : ℝ)| * circleNorm x := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using circleNorm_int_mul_le q x
  exact hh.trans (mul_le_mul hq hx (circleNorm_nonneg _) hC)

/-- Higher coefficients inherit their original order-by-order returns,
with the explicit finite binomial and local power cost. -/
theorem lower_higher_coefficient_circle_bound (P : ℝ[X]) (degree : ℕ) (hP : P.natDegree ≤ degree)
    (d M : ℕ) (x z : ℤ) {V delta : ℝ} (hV : 1 ≤ V) (hdelta : 0 ≤ delta)
    (hz : |(z : ℝ)| ≤ V)
    (returns : ∀ j, 2 ≤ j → j ≤ degree → ∀ k, 2 ≤ k → k ≤ j →
      circleNorm ((d : ℝ) ^ k * P.coeff j / M) ≤ delta)
    {k : ℕ} (hk : 2 ≤ k) :
    circleNorm ((lowerAffineDifference P d x z).coeff k / M) ≤
      ((degree : ℝ) + 1) * (2 : ℝ) ^ degree * V ^ degree * delta := by
  rw [lowerAffineDifference_coeff_higher P d x z hk, hasseDeriv_eval_sum_range P degree hP k z,
    Finset.mul_sum, Finset.sum_div]
  apply (circleNorm_sum_le (Finset.range (degree + 1)) _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range (degree + 1), ((2 : ℝ) ^ degree * V ^ degree * delta) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjDegree : j ≤ degree := by have := Finset.mem_range.mp hj; omega
      by_cases hjk : k ≤ j
      · have he : (d : ℝ) ^ k * ((j.choose k : ℝ) * P.coeff j * (z : ℝ) ^ (j - k)) / M =
          (((j.choose k : ℤ) * z ^ (j - k) : ℤ) : ℝ) * ((d : ℝ) ^ k * P.coeff j / M) := by push_cast; ring
        rw [he]
        exact integer_phase_bound _ _ (by positivity)
          (higher_integer_coefficient_bound hjDegree z hV hz) (returns j (by omega) hjDegree k hk hjk)
      · rw [Nat.choose_eq_zero_of_lt (by omega : j < k)]
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, circleNorm_zero]
        positivity
    _ = _ := by simp; ring

/-- The linear coefficient uses the congruence of the local origins and
only the first original return, with an explicit bounded integer quotient. -/
theorem lower_linear_coefficient_circle_bound (P : ℝ[X]) (degree : ℕ) (hP : P.natDegree ≤ degree)
    (linear d M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R) (hrelation : linear * M = R * d)
    (x z : ℤ) (hcongruent : Int.ModEq (R : ℤ) z x)
    {V delta : ℝ} (hV : 1 ≤ V) (hdelta : 0 ≤ delta)
    (hx : |(x : ℝ)| ≤ V) (hz : |(z : ℝ)| ≤ V)
    (returns : ∀ j, 2 ≤ j → j ≤ degree → circleNorm ((linear : ℝ) * P.coeff j) ≤ delta) :
    circleNorm ((lowerAffineDifference P d x z).coeff 1 / M) ≤
      ((degree : ℝ) + 1) * (2 * degree) * V ^ degree * delta := by
  rw [lowerAffineDifference_coeff_one, derivative_difference_sum P degree hP x z,
    Finset.mul_sum, Finset.sum_div]
  apply (circleNorm_sum_le (Finset.range (degree + 1)) _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range (degree + 1), (2 * (degree : ℝ) * V ^ degree * delta) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjDegree : j ≤ degree := by have := Finset.mem_range.mp hj; omega
      by_cases hjTwo : 2 ≤ j
      · obtain ⟨q, hq, hqBound⟩ := cleared_power_difference hM hR hrelation hcongruent
          (j - 1) degree ((Nat.sub_le _ _).trans hjDegree) hV hx hz
        have he : (d : ℝ) * ((j : ℝ) * P.coeff j * ((z : ℝ) ^ (j - 1) - (x : ℝ) ^ (j - 1))) / M =
            (((j : ℤ) * q : ℤ) : ℝ) * ((linear : ℝ) * P.coeff j) := by
          calc
            _ = (j : ℝ) * P.coeff j * ((d : ℝ) * ((z : ℝ) ^ (j - 1) - (x : ℝ) ^ (j - 1)) / M) := by ring
            _ = _ := by rw [hq]; push_cast; ring
        rw [he]
        apply integer_phase_bound _ _ (by positivity) ?_ (returns j hjTwo hjDegree)
        simp only [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        calc
          _ ≤ (degree : ℝ) * (2 * V ^ degree) :=
            mul_le_mul (by exact_mod_cast hjDegree) hqBound (abs_nonneg _) (Nat.cast_nonneg _)
          _ = _ := by ring
      · have he : (d : ℝ) * ((j : ℝ) * P.coeff j * ((z : ℝ) ^ (j - 1) - (x : ℝ) ^ (j - 1))) / M = 0 := by
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num
        rw [he, circleNorm_zero]
        positivity
    _ = _ := by simp; ring

/-- Paper: b:sp-lowform.
Every coefficient of the actual affine difference divided by the common
modulus has a uniform circle-distance bound from the original constraints. -/
theorem lower_affine_coefficients (P : ℝ[X]) (degree : ℕ) (hP : P.natDegree ≤ degree)
    (linear d M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R) (hrelation : linear * M = R * d)
    (x z : ℤ) (hcongruent : Int.ModEq (R : ℤ) z x)
    {V delta : ℝ} (hV : 1 ≤ V) (hdelta : 0 ≤ delta)
    (hx : |(x : ℝ)| ≤ V) (hz : |(z : ℝ)| ≤ V)
    (linearReturns : ∀ j, 2 ≤ j → j ≤ degree → circleNorm ((linear : ℝ) * P.coeff j) ≤ delta)
    (higherReturns : ∀ j, 2 ≤ j → j ≤ degree → ∀ k, 2 ≤ k → k ≤ j →
      circleNorm ((d : ℝ) ^ k * P.coeff j / M) ≤ delta) (k : ℕ) :
    circleNorm ((lowerAffineDifference P d x z).coeff k / M) ≤
      ((degree : ℝ) + 1) * (2 * degree + (2 : ℝ) ^ degree) * V ^ degree * delta := by
  by_cases hk0 : k = 0
  · subst k
    rw [lowerAffineDifference_coeff_zero, zero_div, circleNorm_zero]
    positivity
  by_cases hk1 : k = 1
  · subst k
    apply (lower_linear_coefficient_circle_bound P degree hP linear d M R hM hR hrelation x z hcongruent hV hdelta hx hz linearReturns).trans
    gcongr
    have hd : (0 : ℝ) ≤ degree := Nat.cast_nonneg _
    have hp : (0 : ℝ) ≤ 2 ^ degree := by positivity
    linarith
  · apply (lower_higher_coefficient_circle_bound P degree hP d M x z hV hdelta hz higherReturns (by omega)).trans
    gcongr
    have hd : (0 : ℝ) ≤ degree := Nat.cast_nonneg _
    have hp : (0 : ℝ) ≤ 2 ^ degree := by positivity
    linarith

end
end GelfondSarnak.Transfer.PolynomialRows
