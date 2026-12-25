import GelfondSarnak.GRH.MangoldtCharacterBounds
import GelfondSarnak.GRH.MangoldtNonunit
import GelfondSarnak.GRH.SignedProgressions

/-!
# The complete Dirichlet-GRH progression lemma

The unit Mangoldt classes retain their principal-character main term.
The nonunit classes use the independent elementary prime-power bound.
Together with the signed theorem this is the original three-weight target.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. Centered Mangoldt character estimates
pass to unit-class prefixes with coefficient mass one. -/
theorem mangoldt_unit_prefix_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus) (hresidue : IsUnit residue)
    {scale : ℝ} (hscale : 2 ≤ scale)
    (hmodulus : (modulus : ℝ) ≤ scale ^ progressionExponent)
    {N : ℕ} (hN : (N : ℝ) ≤ scale) :
    ‖residuePrefixSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) N modulus residue -
      (N : ℂ) / (modulus.totient : ℂ)‖ ≤
        mangoldtCharacterConstant * scale ^ (1 - progressionExponent) := by
  have hsmall : ‖residuePrefixSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
      N modulus residue - (N : ℂ) / (modulus.totient : ℂ)‖ ≤
        mangoldtCharacterConstant * scale ^ (1999 / 2000 : ℝ) := by
    unfold residuePrefixSum
    apply unit_progression_centered_le (Finset.range N) _ residue hresidue (N : ℂ)
      (mul_nonneg mangoldt_constants_positive.2.2.le (Real.rpow_nonneg (by linarith) _))
    intro character
    simpa only [principalResidue, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, mul_comm] using
      mangoldt_character_prefix_bound hGRH character hscale hmodulus hN
  exact hsmall.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [progressionExponent]))
    mangoldt_constants_positive.2.2.le)

/-- Paper: a:grh-progression. The elementary nonunit Mangoldt error
fits the original power saving with the explicit absolute constant twelve. -/
theorem mangoldt_nonunit_budget {scale : ℝ} (hscale : 2 ≤ scale)
    {modulus N : ℕ} (hmodulus : (modulus : ℝ) ≤ scale ^ progressionExponent)
    (hN : (N : ℝ) ≤ scale) :
    ((modulus : ℝ) + 2 * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) ≤
      12 * scale ^ (1 - progressionExponent) := by
  have hscalePositive : 0 < scale := by linarith
  have hscaleOne : 1 ≤ scale := by linarith
  have hroot : Real.sqrt (N : ℝ) ≤ scale ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hN
  have hmodulusRoot : (modulus : ℝ) ≤ scale ^ (1 / 2 : ℝ) :=
    hmodulus.trans (Real.rpow_le_rpow_of_exponent_le hscaleOne (by norm_num [progressionExponent]))
  have hlog : Real.log (N : ℝ) ≤ 4 * scale ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
        Real.log_le_rpow_div (Nat.cast_nonneg N) (by norm_num)
      _ = 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hN (by norm_num)) (by norm_num)
  calc
    _ ≤ (3 * scale ^ (1 / 2 : ℝ)) * (4 * scale ^ (1 / 4 : ℝ)) :=
      mul_le_mul (by linarith) hlog (Real.log_natCast_nonneg N) (by positivity)
    _ = 12 * scale ^ ((1 / 2 : ℝ) + 1 / 4) := by
      rw [Real.rpow_add hscalePositive]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hscaleOne (by norm_num [progressionExponent]))
      (by norm_num)

/-- Paper: a:grh-progression. A centered prefix estimate implies the
full interval estimate with its exact integer-cardinality main term. -/
theorem interval_bound_of_centered_prefix (coefficients : ℕ → ℂ) (mean : ℂ)
    {constant : ℝ} (hconstant : 0 ≤ constant)
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus)
    {scale : ℝ} (hscale : 2 ≤ scale)
    (hmodulus : (modulus : ℝ) ≤ scale ^ progressionExponent)
    {lower upper : ℕ} (hupper : (upper : ℝ) ≤ scale)
    (estimate : ∀ X : ℝ, 2 ≤ X → (modulus : ℝ) ≤ X ^ progressionExponent →
      ∀ N : ℕ, (N : ℝ) ≤ X →
        ‖residuePrefixSum coefficients N modulus residue - mean * N‖ ≤
          constant * X ^ (1 - progressionExponent)) :
    ‖(∑ n ∈ (Finset.Icc lower upper).filter
      (fun n : ℕ => (n : ZMod modulus) = residue), coefficients n) -
        mean * ((Finset.Icc lower upper).card : ℂ)‖ ≤
          (4 * constant) * scale ^ (1 - progressionExponent) := by
  by_cases horder : lower ≤ upper
  · have hscalePositive : 0 < scale := by linarith
    have hdoubleModulus : (modulus : ℝ) ≤ (2 * scale) ^ progressionExponent :=
      hmodulus.trans (Real.rpow_le_rpow hscalePositive.le (by linarith)
        (by norm_num [progressionExponent]))
    have hdoubleScale : 2 ≤ 2 * scale := by linarith
    have hupperPrefix : ((upper + 1 : ℕ) : ℝ) ≤ 2 * scale := by push_cast; linarith
    have hlowerPrefix : (lower : ℝ) ≤ 2 * scale :=
      (by exact_mod_cast horder : (lower : ℝ) ≤ upper).trans (by linarith)
    have hpower : (2 * scale) ^ (1 - progressionExponent) ≤
        2 * scale ^ (1 - progressionExponent) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hscalePositive.le]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [progressionExponent])
        _ = 2 := Real.rpow_one 2
    have hcard : ((Finset.Icc lower upper).card : ℂ) =
        ((upper + 1 : ℕ) : ℂ) - (lower : ℂ) := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega : lower ≤ upper + 1)]
    have heq : (∑ n ∈ (Finset.Icc lower upper).filter
        (fun n : ℕ => (n : ZMod modulus) = residue), coefficients n) -
          mean * ((Finset.Icc lower upper).card : ℂ) =
      (residuePrefixSum coefficients (upper + 1) modulus residue - mean * (upper + 1 : ℕ)) -
        (residuePrefixSum coefficients lower modulus residue - mean * lower) := by
      rw [residue_interval_eq_sub_prefix coefficients modulus residue (by omega), hcard]
      ring
    rw [heq]
    apply (norm_sub_le _ _).trans
    have hfirst := estimate (2 * scale) hdoubleScale hdoubleModulus (upper + 1) hupperPrefix
    have hsecond := estimate (2 * scale) hdoubleScale hdoubleModulus lower hlowerPrefix
    have hscaled := mul_le_mul_of_nonneg_left hpower hconstant
    nlinarith
  · rw [Finset.Icc_eq_empty_of_lt (by omega)]
    simp only [Finset.filter_empty, Finset.sum_empty, Finset.card_empty,
      Nat.cast_zero, mul_zero, sub_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hconstant) (Real.rpow_nonneg (by linarith) _)

/-- Paper: a:grh-progression; source z1:GRH. The complete Mangoldt
case includes the principal-character main term on every unit class and
zero main term on every nonunit class. -/
theorem grh_mangoldt_progression_estimate
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 2 ≤ X → ∀ modulus : ℕ, 1 ≤ modulus →
        (modulus : ℝ) ≤ X ^ progressionExponent →
        ∀ (residue : ZMod modulus) (lower upper : ℕ),
          1 ≤ lower → (upper : ℝ) ≤ X →
            ‖progressionSum .vonMangoldt lower upper modulus residue -
              progressionMainTerm .vonMangoldt lower upper modulus residue‖ ≤
                C * X ^ (1 - progressionExponent) := by
  have hconstant := mangoldt_constants_positive.2.2
  refine ⟨4 * mangoldtCharacterConstant + 12, by positivity, ?_⟩
  intro X hX modulus hmodulusPositive hmodulus residue lower upper hlower hupper
  letI : NeZero modulus := ⟨by omega⟩
  have hpower : 0 ≤ X ^ (1 - progressionExponent) := Real.rpow_nonneg (by linarith) _
  by_cases hunit : IsUnit residue
  · have h := interval_bound_of_centered_prefix (lower := lower)
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
      ((modulus.totient : ℂ)⁻¹) hconstant.le residue hX hmodulus hupper
      (fun Y hY hmodulusY N hN => by
        simpa only [div_eq_mul_inv, mul_comm] using
          mangoldt_unit_prefix_bound hGRH residue hunit hY hmodulusY hN)
    have hmain : progressionMainTerm .vonMangoldt lower upper modulus residue =
        (modulus.totient : ℂ)⁻¹ * ((Finset.Icc lower upper).card : ℂ) := by
      simp [progressionMainTerm, hunit, div_eq_mul_inv, mul_comm]
    rw [hmain]
    apply (show ‖progressionSum .vonMangoldt lower upper modulus residue -
        (modulus.totient : ℂ)⁻¹ * ((Finset.Icc lower upper).card : ℂ)‖ ≤
          (4 * mangoldtCharacterConstant) * X ^ (1 - progressionExponent) from
        by simpa [progressionSum, Targets.ArithmeticWeight.value] using h).trans
    nlinarith
  · have hN : ((max upper 1 : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le hupper (by linarith)
    have h := (mangoldt_nonunit_interval_le residue hunit (le_max_right upper 1)
      hlower (le_max_left upper 1)).trans (mangoldt_nonunit_budget hX hmodulus hN)
    have hsmall : ‖progressionSum .vonMangoldt lower upper modulus residue -
        progressionMainTerm .vonMangoldt lower upper modulus residue‖ ≤
          12 * X ^ (1 - progressionExponent) := by
      simpa [progressionSum, progressionMainTerm, hunit, Targets.ArithmeticWeight.value] using h
    apply hsmall.trans
    nlinarith

/-- Paper: a:grh-progression; source z1:GRH. The full original
three-weight progression estimate follows from Dirichlet GRH alone. -/
theorem progressionEstimate_of_GRH
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) : ProgressionEstimate := by
  obtain ⟨signedConstant, hsignedConstant, hsigned⟩ := grh_signed_progression_estimate hGRH
  obtain ⟨primeConstant, hprimeConstant, hprime⟩ := grh_mangoldt_progression_estimate hGRH
  refine ⟨signedConstant + primeConstant, add_pos hsignedConstant hprimeConstant, ?_⟩
  intro X hX modulus hmodulusPositive hmodulus residue lower upper hlower hupper weight hweight
  have hpower : 0 ≤ X ^ (1 - progressionExponent) := Real.rpow_nonneg (by linarith) _
  rcases hweight with hweight | rfl
  · apply (hsigned X hX modulus hmodulusPositive hmodulus residue lower upper
      hlower hupper weight hweight).trans
    exact mul_le_mul_of_nonneg_right (by linarith) hpower
  · apply (hprime X hX modulus hmodulusPositive hmodulus residue lower upper hlower hupper).trans
    exact mul_le_mul_of_nonneg_right (by linarith) hpower

end

end GelfondSarnak.GRH
