import GelfondSarnak.GRH.PolynomialMajorArcs
import GelfondSarnak.GRH.Exponents

/-!
# The power saving in the polynomial major-arc step

The exact finite estimate is evaluated at the cutoff from the paper.
All constants are chosen before the polynomial and interval parameters.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:polynomial-twist. The next prescribed saving fits within
one half of the preceding saving. -/
theorem polynomialExponent_succ_le_half (degree : ℕ) :
    polynomialExponent (degree + 1) ≤ polynomialExponent degree / 2 := by
  have hdegree : (1 : ℝ) ≤ ((degree + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos degree
  have hsquare : (1 : ℝ) ≤ ((degree + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hdegree
  have hpower : (1 : ℝ) ≤ (4 : ℝ) ^ (degree + 1) := one_le_pow₀ (by norm_num)
  have hproduct : (1 : ℝ) ≤ ((degree + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ (degree + 1) :=
    le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1)
      (mul_le_mul hsquare hpower (by norm_num) (by positivity))
  change polynomialExponent degree /
      (1024 * ((degree + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ (degree + 1)) ≤
    polynomialExponent degree / 2
  exact div_le_div_of_nonneg_left (polynomialExponent_pos degree).le
    (by norm_num) (by nlinarith [hproduct])

/-- Paper: a:polynomial-twist. Retaining the closed final endpoint
costs at most `2^degree` in the slow monomial variation. -/
theorem monomial_error_at_successor_le (N degree : ℕ) (delta R : ℝ)
    (hN : 1 ≤ N) (hdelta : |delta| * (N : ℝ) ^ degree ≤ R) :
    |delta| * ((N + 1 : ℕ) : ℝ) ^ degree ≤ (2 : ℝ) ^ degree * R := by
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsuccessor : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    push_cast
    linarith
  calc
    _ ≤ |delta| * (2 * (N : ℝ)) ^ degree :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hsuccessor degree) (abs_nonneg delta)
    _ = (2 : ℝ) ^ degree * (|delta| * (N : ℝ) ^ degree) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdelta (by positivity)

/-- Paper: a:polynomial-twist. The complete finite interval multiplier
has the quadratic cutoff cost and an explicit degree-only constant. -/
theorem majorArc_interval_cost_le (N degree modulus : ℕ) (delta R bound : ℝ)
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hbound : 0 ≤ bound)
    (hmodulus : (modulus : ℝ) ≤ R)
    (hdelta : |delta| * (N : ℝ) ^ degree ≤ R) :
    (modulus : ℝ) * bound *
        (1 + 2 * Real.pi * |delta| * ((N + 1 : ℕ) : ℝ) ^ degree) ≤
      (1 + 2 * Real.pi * (2 : ℝ) ^ degree) * R ^ 2 * bound := by
  have hRnonneg : 0 ≤ R := le_trans zero_le_one hR
  have hvariation := monomial_error_at_successor_le N degree delta R hN hdelta
  have hscaled := mul_le_mul_of_nonneg_left hvariation
    (show 0 ≤ 2 * Real.pi by positivity)
  have hfactor : 1 + 2 * Real.pi * |delta| * ((N + 1 : ℕ) : ℝ) ^ degree ≤
      (1 + 2 * Real.pi * (2 : ℝ) ^ degree) * R := by nlinarith [hscaled]
  have hnonnegative : 0 ≤ 1 + 2 * Real.pi * |delta| * ((N + 1 : ℕ) : ℝ) ^ degree := by
    positivity
  calc
    _ ≤ (R * bound) * ((1 + 2 * Real.pi * (2 : ℝ) ^ degree) * R) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hmodulus hbound) hfactor
        hnonnegative (mul_nonneg hRnonneg hbound)
    _ = _ := by ring

/-- Paper: a:polynomial-twist. The prescribed cutoff exactly consumes
one half of the previous power saving. -/
theorem majorArc_rpow_identity (N epsilon : ℝ) (hN : 0 < N) :
    (N ^ (epsilon / 4)) ^ (2 : ℕ) * N ^ (1 - epsilon) =
      N ^ (1 - epsilon / 2) := by
  rw [pow_two, ← Real.rpow_add hN, ← Real.rpow_add hN]
  congr 1
  ring

/-- Paper: a:polynomial-twist. The full major-arc bound at the next
degree follows from the preceding progression estimate with the exact
cutoff and saving of the paper. The minor-arc alternative remains separate. -/
theorem polynomial_majorArc_power_saving (degree : ℕ)
    (hlowerDegree : PolynomialTwistEstimate degree) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ polynomial : Polynomial ℝ, polynomial.natDegree ≤ degree →
        ∀ modulus : ℕ, 1 ≤ modulus →
          (modulus : ℝ) ≤ (N : ℝ) ^ (polynomialExponent degree / 4) →
          ∀ (numerator : ℤ) (delta : ℝ),
            |delta| * (N : ℝ) ^ (degree + 1) ≤
              (N : ℝ) ^ (polynomialExponent degree / 4) →
            ∀ lower upper : ℕ, 1 ≤ lower → upper ≤ N →
              ∀ weight : Targets.ArithmeticWeight, IsSignedWeight weight →
                ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) *
                  e (polynomial.eval (n : ℝ) +
                    ((numerator : ℝ) / (modulus : ℝ) + delta) *
                      (n : ℝ) ^ (degree + 1))‖ ≤
                  C * (N : ℝ) ^ (1 - polynomialExponent (degree + 1)) := by
  obtain ⟨C, hC, hestimate⟩ := polynomial_majorArc_of_lower_degree degree hlowerDegree
  let K : ℝ := 1 + 2 * Real.pi * (2 : ℝ) ^ (degree + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro N hN polynomial hpolynomial modulus hmodulus hcutoff numerator delta hdelta
    lower upper hlower hupper weight hweight
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  let R : ℝ := (N : ℝ) ^ (polynomialExponent degree / 4)
  have hR : 1 ≤ R := Real.one_le_rpow hNreal (by
    exact div_nonneg (polynomialExponent_pos degree).le (by norm_num))
  have hbase := hestimate N hN polynomial hpolynomial modulus hmodulus numerator delta lower
    upper hlower hupper weight hweight
  have hcost := majorArc_interval_cost_le N (degree + 1) modulus delta R
    (C * (N : ℝ) ^ (1 - polynomialExponent degree))
    (by omega) hR (by positivity) hcutoff hdelta
  have hidentity : R ^ 2 * (N : ℝ) ^ (1 - polynomialExponent degree) =
      (N : ℝ) ^ (1 - polynomialExponent degree / 2) :=
    majorArc_rpow_identity (N : ℝ) (polynomialExponent degree) hNpos
  have hpower : (N : ℝ) ^ (1 - polynomialExponent degree / 2) ≤
      (N : ℝ) ^ (1 - polynomialExponent (degree + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hNreal
      (sub_le_sub_left (polynomialExponent_succ_le_half degree) 1)
  calc
    _ ≤ K * R ^ 2 * (C * (N : ℝ) ^ (1 - polynomialExponent degree)) := hbase.trans hcost
    _ = (K * C) * (N : ℝ) ^ (1 - polynomialExponent degree / 2) := by
      rw [← hidentity]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpower (mul_pos hK hC).le

end

end GelfondSarnak.GRH
