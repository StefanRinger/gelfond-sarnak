import GelfondSarnak.GRH.PolynomialBase
import GelfondSarnak.GRH.SignedProgressions

/-!
# The actual signed GRH base of polynomial induction

Only the proved Mobius and Liouville progression estimates are used.
The von Mangoldt endpoint is not required for the degree-zero base.
-/

set_option autoImplicit false

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:polynomial-twist, degree-zero base case. The signed
progression theorem under the unchanged Dirichlet-GRH parameter implies
the uniform bound at arbitrary moduli, including the large-modulus range. -/
theorem grh_polynomialTwistEstimate_zero
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) :
    PolynomialTwistEstimate 0 := by
  obtain ⟨C, hC, hestimate⟩ := grh_signed_progression_estimate hGRH
  refine ⟨C + 2, by linarith, ?_⟩
  intro N hN polynomial hpolynomial modulus hmodulus residue lower upper hlower hupper
    weight hweight
  letI : NeZero modulus := ⟨by omega⟩
  rw [constant_polynomial_progression_norm weight polynomial hpolynomial]
  change ‖progressionSum weight lower upper modulus residue‖ ≤
    (C + 2) * (N : ℝ) ^ (1 - progressionExponent)
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hpower : 0 ≤ (N : ℝ) ^ (1 - progressionExponent) := by positivity
  by_cases hsmall : (modulus : ℝ) ≤ (N : ℝ) ^ progressionExponent
  · have h := hestimate (N : ℝ) hNreal modulus hmodulus hsmall residue lower upper hlower
      (by exact_mod_cast hupper) weight hweight
    rw [signedWeight_mainTerm_eq_zero weight hweight, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hpower)
  · have hdenominator : (N : ℝ) ^ progressionExponent ≤ modulus :=
      le_of_lt (lt_of_not_ge hsmall)
    have hquotient : (N : ℝ) / (modulus : ℝ) ≤
        (N : ℝ) ^ (1 - progressionExponent) := by
      rw [Real.rpow_sub hNpos, Real.rpow_one]
      exact div_le_div_of_nonneg_left (le_of_lt hNpos)
        (Real.rpow_pos_of_pos hNpos _) hdenominator
    have hone : (1 : ℝ) ≤ (N : ℝ) ^ (1 - progressionExponent) :=
      Real.one_le_rpow (by linarith) (by norm_num [progressionExponent])
    have htrivial := signedWeight_progression_trivial weight hweight lower upper N modulus
      hupper residue
    have hscaled : 2 * (N : ℝ) ^ (1 - progressionExponent) ≤
        (C + 2) * (N : ℝ) ^ (1 - progressionExponent) :=
      mul_le_mul_of_nonneg_right (by linarith) hpower
    have hmiddle : (N : ℝ) / (modulus : ℝ) + 1 ≤
        2 * (N : ℝ) ^ (1 - progressionExponent) := by linarith
    exact (htrivial.trans hmiddle).trans hscaled


end

end GelfondSarnak.GRH
