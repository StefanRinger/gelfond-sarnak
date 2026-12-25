import GelfondSarnak.GRH.SignedCharacterBounds
import GelfondSarnak.GRH.NonunitPrefixBounds
import GelfondSarnak.GRH.CharacterProgressions
import GelfondSarnak.GRH.Targets
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The signed cases of the GRH progression lemma

The von Mangoldt case, with its main term, is treated separately. This module proves the
Möbius and Liouville cases, with the original exponent, all residue classes, real ambient
scales, and both interval endpoints.
-/

set_option autoImplicit false

open scoped BigOperators Classical ArithmeticFunction.Moebius

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:grh-progression. Mobius unit-class prefixes inherit the
character estimate with no totient or modulus factor. -/
theorem moebius_unit_prefix_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus) (hresidue : IsUnit residue)
    {scale : ℝ} (hscale : 2 ≤ scale)
    (hmodulus : (modulus : ℝ) ≤ scale ^ (1 / 20000 : ℝ))
    {N : ℕ} (hN : (N : ℝ) ≤ scale) :
    ‖residuePrefixSum (fun n : ℕ => (μ n : ℂ)) N modulus residue‖ ≤
      signedCharacterConstant * scale ^ (1999 / 2000 : ℝ) := by
  apply unit_progression_sum_le (Finset.range N) _ residue hresidue
    (mul_nonneg signed_constants_positive.2.le (Real.rpow_nonneg (by linarith) _))
  intro character
  simpa only [mul_comm] using moebius_character_prefix_bound hGRH character hscale hmodulus hN

/-- Paper: a:grh-progression. Liouville unit-class prefixes inherit
the uniform character bound without any modulus loss. -/
theorem liouville_unit_prefix_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus) (hresidue : IsUnit residue)
    {scale : ℝ} (hscale : 2 ≤ scale)
    (hmodulus : (modulus : ℝ) ≤ scale ^ (1 / 20000 : ℝ))
    {N : ℕ} (hN : (N : ℝ) ≤ scale) :
    ‖residuePrefixSum (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ)) N modulus residue‖ ≤
      signedCharacterConstant * scale ^ (1999 / 2000 : ℝ) := by
  apply unit_progression_sum_le (Finset.range N) _ residue hresidue
    (mul_nonneg signed_constants_positive.2.le (Real.rpow_nonneg (by linarith) _))
  intro character
  simpa only [mul_comm] using liouville_character_prefix_bound hGRH character hscale hmodulus hN

/-- Paper: a:grh-progression. The fixed saving leaves enough room
for the Mobius decomposition into at most one modulus of unit classes. -/
theorem nonunit_modulus_budget {scale : ℝ} (hscale : 2 ≤ scale)
    {modulus : ℕ} (hmodulus : (modulus : ℝ) ≤ scale ^ (1 / 20000 : ℝ)) :
    (modulus : ℝ) * (signedCharacterConstant * scale ^ (1999 / 2000 : ℝ)) ≤
      signedCharacterConstant * scale ^ (1 - progressionExponent) := by
  have hscalePositive : 0 < scale := by linarith
  calc
    _ = signedCharacterConstant * ((modulus : ℝ) * scale ^ (1999 / 2000 : ℝ)) := by ring
    _ ≤ signedCharacterConstant *
        (scale ^ (1 / 20000 : ℝ) * scale ^ (1999 / 2000 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmodulus (by positivity))
        signed_constants_positive.2.le
    _ = signedCharacterConstant * scale ^ ((1 / 20000 : ℝ) + 1999 / 2000) := by
      rw [Real.rpow_add hscalePositive]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [progressionExponent]))
      signed_constants_positive.2.le

/-- Paper: a:grh-progression. Mobius prefixes in every residue class
satisfy the original progression exponent under Dirichlet GRH. -/
theorem moebius_all_prefix_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus)
    {scale : ℝ} (hscale : 2 ≤ scale)
    (hmodulus : (modulus : ℝ) ≤ scale ^ progressionExponent)
    {N : ℕ} (hN : (N : ℝ) ≤ scale) :
    ‖residuePrefixSum (fun n : ℕ => (μ n : ℂ)) N modulus residue‖ ≤
      signedCharacterConstant * scale ^ (1 - progressionExponent) := by
  apply (moebius_all_residue_prefix_le residue N
    (mul_nonneg signed_constants_positive.2.le (Real.rpow_nonneg (by linarith) _)) ?_).trans
    (nonunit_modulus_budget hscale hmodulus)
  intro unitResidue hunit M hM
  exact moebius_unit_prefix_bound hGRH unitResidue hunit hscale hmodulus
    ((by exact_mod_cast hM : (M : ℝ) ≤ N).trans hN)

/-- Paper: a:grh-progression. Liouville prefixes in every residue
class satisfy the same exponent, including all gcd reductions. -/
theorem liouville_all_prefix_bound
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet)
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus)
    {scale : ℝ} (hscale : 2 ≤ scale)
    (hmodulus : (modulus : ℝ) ≤ scale ^ progressionExponent)
    {N : ℕ} (hN : (N : ℝ) ≤ scale) :
    ‖residuePrefixSum (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ)) N modulus residue‖ ≤
      signedCharacterConstant * scale ^ (1 - progressionExponent) := by
  have hsmall : ‖residuePrefixSum (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ))
      N modulus residue‖ ≤ signedCharacterConstant * scale ^ (1999 / 2000 : ℝ) := by
    apply liouville_all_residue_prefix_le residue N
      (mul_nonneg signed_constants_positive.2.le (Real.rpow_nonneg (by linarith) _))
    intro reduced hreduced hle unitResidue hunit M hM
    letI : NeZero reduced := ⟨by omega⟩
    exact liouville_unit_prefix_bound hGRH unitResidue hunit hscale
      ((by exact_mod_cast hle : (reduced : ℝ) ≤ modulus).trans hmodulus)
      ((by exact_mod_cast hM : (M : ℝ) ≤ N).trans hN)
  exact hsmall.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [progressionExponent]))
    signed_constants_positive.2.le)

/-- Paper: a:grh-progression. Exact interval subtraction for the
actual finite residue-class prefixes. -/
theorem residue_interval_eq_sub_prefix (coefficients : ℕ → ℂ)
    (modulus : ℕ) (residue : ZMod modulus) {lower upper : ℕ} (horder : lower ≤ upper + 1) :
    (∑ n ∈ (Finset.Icc lower upper).filter
      (fun n : ℕ => (n : ZMod modulus) = residue), coefficients n) =
        residuePrefixSum coefficients (upper + 1) modulus residue -
          residuePrefixSum coefficients lower modulus residue := by
  simp only [residuePrefixSum, Finset.sum_filter]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ horder]

/-- Paper: a:grh-progression. A uniform prefix estimate on the
ambient scale implies the full two-endpoint interval estimate. -/
theorem signed_interval_of_prefix_bound (coefficients : ℕ → ℂ)
    {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus)
    {scale : ℝ} (hscale : 2 ≤ scale)
    (hmodulus : (modulus : ℝ) ≤ scale ^ progressionExponent)
    {lower upper : ℕ} (hupper : (upper : ℝ) ≤ scale)
    (estimate : ∀ X : ℝ, 2 ≤ X → (modulus : ℝ) ≤ X ^ progressionExponent →
      ∀ N : ℕ, (N : ℝ) ≤ X → ‖residuePrefixSum coefficients N modulus residue‖ ≤
        signedCharacterConstant * X ^ (1 - progressionExponent)) :
    ‖∑ n ∈ (Finset.Icc lower upper).filter
      (fun n : ℕ => (n : ZMod modulus) = residue), coefficients n‖ ≤
        (4 * signedCharacterConstant) * scale ^ (1 - progressionExponent) := by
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
    rw [residue_interval_eq_sub_prefix coefficients modulus residue (by omega)]
    apply (norm_sub_le _ _).trans
    have hfirst := estimate (2 * scale) hdoubleScale hdoubleModulus (upper + 1) hupperPrefix
    have hsecond := estimate (2 * scale) hdoubleScale hdoubleModulus lower hlowerPrefix
    have hscaled := mul_le_mul_of_nonneg_left hpower signed_constants_positive.2.le
    nlinarith
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) signed_constants_positive.2.le)
      (Real.rpow_nonneg (by linarith) _)

/-- Paper: a:grh-progression; source z1:GRH. The complete signed
part of the progression lemma, with the original exponent, all residue
classes, real scales, and both interval endpoints. The von Mangoldt case
is not part of this theorem. -/
theorem grh_signed_progression_estimate
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 2 ≤ X → ∀ modulus : ℕ, 1 ≤ modulus →
        (modulus : ℝ) ≤ X ^ progressionExponent →
        ∀ (residue : ZMod modulus) (lower upper : ℕ),
          1 ≤ lower → (upper : ℝ) ≤ X →
          ∀ weight : Targets.ArithmeticWeight, IsSignedWeight weight →
            ‖progressionSum weight lower upper modulus residue -
              progressionMainTerm weight lower upper modulus residue‖ ≤
                C * X ^ (1 - progressionExponent) := by
  refine ⟨4 * signedCharacterConstant, mul_pos (by norm_num) signed_constants_positive.2, ?_⟩
  intro X hX modulus hmodulusPositive hmodulus residue lower upper _hLower hupper weight hweight
  letI : NeZero modulus := ⟨by omega⟩
  rcases hweight with rfl | rfl
  · simp only [progressionMainTerm, reduceCtorEq, false_and, ↓reduceIte, sub_zero]
    simpa [progressionSum, Targets.ArithmeticWeight.value] using
      signed_interval_of_prefix_bound (lower := lower) (fun n : ℕ => (μ n : ℂ)) residue hX hmodulus hupper
        (fun Y hY hmodulusY N hN => moebius_all_prefix_bound hGRH residue hY hmodulusY hN)
  · simp only [progressionMainTerm, reduceCtorEq, false_and, ↓reduceIte, sub_zero]
    simpa [progressionSum, Targets.ArithmeticWeight.value] using
      signed_interval_of_prefix_bound (lower := lower)
        (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ)) residue hX hmodulus hupper
        (fun Y hY hmodulusY N hN => liouville_all_prefix_bound hGRH residue hY hmodulusY hN)

end

end GelfondSarnak.GRH
