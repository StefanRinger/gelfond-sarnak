import GelfondSarnak.GRH.PartialSummation
import GelfondSarnak.GRH.Targets
import GelfondSarnak.Foundation.Characters

/-!
# The finite major-arc step for real polynomial phases

The rational monomial phase is constant on each residue class. Its
coefficients have modulus one, so splitting the classes costs precisely
the modulus. The slowly varying remainder is charged by the proved
finite Abel-summation estimate.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:polynomial-twist. A rational monomial phase is an actual
finite additive character, including degree zero. -/
theorem rational_monomial_character_normalized (modulus : ℕ) [NeZero modulus]
    (numerator : ZMod modulus) (degree n : ℕ) :
    e ((numerator.val : ℝ) / (modulus : ℝ) * (n : ℝ) ^ degree) =
      ZMod.stdAddChar (numerator * (n : ZMod modulus) ^ degree) := by
  simpa only [Nat.cast_pow] using
    (stdAddChar_mul_natCast_eq_e modulus numerator (n ^ degree)).symm

/-- Paper: a:polynomial-twist. The character identity also uses arbitrary
integer numerators, so no reduction of real leading coefficients is hidden. -/
theorem rational_monomial_character (modulus : ℕ) [NeZero modulus]
    (numerator : ℤ) (degree n : ℕ) :
    e ((numerator : ℝ) / (modulus : ℝ) * (n : ℝ) ^ degree) =
      ZMod.stdAddChar ((numerator : ZMod modulus) * (n : ZMod modulus) ^ degree) := by
  have hcast : ((numerator * (n : ℤ) ^ degree : ℤ) : ZMod modulus) =
      (numerator : ZMod modulus) * (n : ZMod modulus) ^ degree := by
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [← hcast, ZMod.stdAddChar_coe, e_eq_exp]
  congr 1
  push_cast
  ring

/-- Paper: a:polynomial-twist. Exact decomposition of a major-arc
monomial phase into residue classes and its real remainder. -/
theorem majorArc_sum_eq_residue_sum (coefficients : ℕ → ℂ)
    (N degree modulus : ℕ) [NeZero modulus]
    (numerator : ℤ) (delta : ℝ) :
    (∑ n ∈ Finset.range N, coefficients n *
      e (((numerator : ℝ) / (modulus : ℝ) + delta) * (n : ℝ) ^ degree)) =
    ∑ residue : ZMod modulus,
      ZMod.stdAddChar ((numerator : ZMod modulus) * residue ^ degree) *
        ∑ n ∈ Finset.range N,
          (if (n : ZMod modulus) = residue then coefficients n else 0) *
            e (delta * (n : ℝ) ^ degree) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [add_mul, e_add, rational_monomial_character]
  ring

/-- Paper: a:polynomial-twist. The major-arc degree step has the exact
cost `modulus * (1 + 2 pi |delta| N^degree)` relative to the lower-degree
prefix bound in each residue class. This statement has no GRH input. -/
theorem majorArc_monomial_sum_le (coefficients : ℕ → ℂ)
    (N degree modulus : ℕ) [NeZero modulus]
    (numerator : ℤ) (delta : ℝ)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hprefix : ∀ residue : ZMod modulus,
      Arithmetic.PrefixSumBound
        (fun n => if (n : ZMod modulus) = residue then coefficients n else 0)
        N bound) :
    ‖∑ n ∈ Finset.range N, coefficients n *
      e (((numerator : ℝ) / (modulus : ℝ) + delta) * (n : ℝ) ^ degree)‖ ≤
        (modulus : ℝ) * bound *
          (1 + 2 * Real.pi * |delta| * (N : ℝ) ^ degree) := by
  classical
  rw [majorArc_sum_eq_residue_sum]
  calc
    _ ≤ ∑ residue : ZMod modulus,
        ‖ZMod.stdAddChar ((numerator : ZMod modulus) * residue ^ degree) *
          ∑ n ∈ Finset.range N,
            (if (n : ZMod modulus) = residue then coefficients n else 0) *
              e (delta * (n : ℝ) ^ degree)‖ := norm_sum_le _ _
    _ ≤ ∑ _residue : ZMod modulus,
        bound * (1 + 2 * Real.pi * |delta| * (N : ℝ) ^ degree) := by
      apply Finset.sum_le_sum
      intro residue hresidue
      rw [norm_mul, stdAddChar_eq_e, norm_e, one_mul]
      exact monomial_phase_sum_le _ N degree delta hbound (hprefix residue)
    _ = _ := by simp [ZMod.card]; ring

/-- Paper: a:polynomial-twist. The two major-arc costs are exactly
quadratic in the denominator cutoff. The assumption on the approximation
error is expressed without division, so it also makes sense at zero. -/
theorem majorArc_cost_le (N degree modulus : ℕ) (delta R bound : ℝ)
    (hbound : 0 ≤ bound) (hR : 1 ≤ R) (hmodulus : (modulus : ℝ) ≤ R)
    (hdelta : |delta| * (N : ℝ) ^ degree ≤ R) :
    (modulus : ℝ) * bound *
        (1 + 2 * Real.pi * |delta| * (N : ℝ) ^ degree) ≤
      (1 + 2 * Real.pi) * R ^ 2 * bound := by
  have hRnonneg : 0 ≤ R := le_trans zero_le_one hR
  have hdelta' := mul_le_mul_of_nonneg_left hdelta
    (show 0 ≤ 2 * Real.pi by positivity)
  have hfactor : 1 + 2 * Real.pi * |delta| * (N : ℝ) ^ degree ≤
      (1 + 2 * Real.pi) * R := by nlinarith [hdelta']
  have hnonnegative : 0 ≤ 1 + 2 * Real.pi * |delta| * (N : ℝ) ^ degree := by
    positivity
  calc
    _ ≤ (R * bound) * ((1 + 2 * Real.pi) * R) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hmodulus hbound) hfactor
        hnonnegative (mul_nonneg hRnonneg hbound)
    _ = _ := by ring

/-- Paper: a:polynomial-twist. Prefix sums of an interval mask retain
the original closed interval endpoints; this identifies the bound needed
by the finite major-arc step with genuine progression sums. -/
theorem interval_progression_prefix_eq (coefficients : ℕ → ℂ)
    (lower upper modulus k : ℕ) (hlower : 1 ≤ lower)
    (residue : ZMod modulus) :
    (∑ n ∈ Finset.range k,
      if (n : ZMod modulus) = residue then
        (if lower ≤ n ∧ n ≤ upper then coefficients n else 0) else 0) =
      ∑ n ∈ (Finset.Icc lower (min upper (k - 1))).filter
        (fun n : ℕ => (n : ZMod modulus) = residue), coefficients n := by
  classical
  have hsets : (Finset.range k).filter
      (fun n : ℕ => (n : ZMod modulus) = residue ∧ lower ≤ n ∧ n ≤ upper) =
      (Finset.Icc lower (min upper (k - 1))).filter
        (fun n : ℕ => (n : ZMod modulus) = residue) := by
    ext n
    by_cases hresidue : (n : ZMod modulus) = residue
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
        hresidue, true_and, and_true, le_min_iff]
      omega
    · simp [Finset.mem_filter, hresidue]
  rw [← hsets, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> simp_all

/-- Paper: a:polynomial-twist. Exact conversion from a closed interval
to the interval mask used by finite partial summation. -/
theorem interval_sum_eq_range_mask (coefficients : ℕ → ℂ)
    (lower upper N : ℕ) (hupper : upper ≤ N) :
    (∑ n ∈ Finset.Icc lower upper, coefficients n) =
      ∑ n ∈ Finset.range (N + 1),
        if lower ≤ n ∧ n ≤ upper then coefficients n else 0 := by
  classical
  have hsets : (Finset.range (N + 1)).filter
      (fun n : ℕ => lower ≤ n ∧ n ≤ upper) = Finset.Icc lower upper := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← hsets, Finset.sum_filter]

/-- Paper: a:polynomial-twist. The major-arc transformation retains
arbitrary initial and final endpoints. Its hypothesis is precisely a
bound for the lower-degree phase on each residue class and prefix. -/
theorem majorArc_polynomial_sum_le (weight : Targets.ArithmeticWeight)
    (polynomial : Polynomial ℝ) (N degree modulus lower upper : ℕ)
    [NeZero modulus] (numerator : ℤ) (delta : ℝ)
    (hlower : 1 ≤ lower) (hupper : upper ≤ N)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hestimate : ∀ (residue : ZMod modulus) (endpoint : ℕ), endpoint ≤ N →
      ‖polynomialProgressionSum weight polynomial lower endpoint modulus residue‖ ≤ bound) :
    ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) *
      e (polynomial.eval (n : ℝ) +
        ((numerator : ℝ) / (modulus : ℝ) + delta) * (n : ℝ) ^ degree)‖ ≤
      (modulus : ℝ) * bound *
        (1 + 2 * Real.pi * |delta| * ((N + 1 : ℕ) : ℝ) ^ degree) := by
  classical
  let coefficients : ℕ → ℂ := fun n =>
    if lower ≤ n ∧ n ≤ upper then
      (weight.value n : ℂ) * e (polynomial.eval (n : ℝ)) else 0
  have hprefix : ∀ residue : ZMod modulus,
      Arithmetic.PrefixSumBound
        (fun n => if (n : ZMod modulus) = residue then coefficients n else 0)
        (N + 1) bound := by
    intro residue k hk
    dsimp [coefficients]
    rw [interval_progression_prefix_eq _ lower upper modulus k hlower residue]
    exact hestimate residue (min upper (k - 1)) ((min_le_left _ _).trans hupper)
  have h := majorArc_monomial_sum_le coefficients (N + 1) degree modulus
    numerator delta hbound hprefix
  rw [interval_sum_eq_range_mask _ lower upper N hupper]
  simpa only [coefficients, ite_mul, zero_mul, e_add, mul_assoc] using h

/-- Paper: a:polynomial-twist. A proved progression estimate at degree
`degree` supplies the major-arc part of the next degree, with a constant
chosen before all coefficients, intervals, moduli and residues. This is
only the major-arc step. -/
theorem polynomial_majorArc_of_lower_degree (degree : ℕ)
    (hlowerDegree : PolynomialTwistEstimate degree) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ polynomial : Polynomial ℝ, polynomial.natDegree ≤ degree →
        ∀ modulus : ℕ, 1 ≤ modulus → ∀ numerator : ℤ,
          ∀ (delta : ℝ) (lower upper : ℕ), 1 ≤ lower → upper ≤ N →
            ∀ weight : Targets.ArithmeticWeight, IsSignedWeight weight →
              ‖∑ n ∈ Finset.Icc lower upper, (weight.value n : ℂ) *
                e (polynomial.eval (n : ℝ) +
                  ((numerator : ℝ) / (modulus : ℝ) + delta) *
                    (n : ℝ) ^ (degree + 1))‖ ≤
                (modulus : ℝ) * (C * (N : ℝ) ^ (1 - polynomialExponent degree)) *
                  (1 + 2 * Real.pi * |delta| * ((N + 1 : ℕ) : ℝ) ^ (degree + 1)) := by
  obtain ⟨C, hC, hestimate⟩ := hlowerDegree
  refine ⟨C, hC, ?_⟩
  intro N hN polynomial hpolynomial modulus hmodulus numerator delta lower upper hlower hupper
    weight hweight
  letI : NeZero modulus := ⟨by omega⟩
  apply majorArc_polynomial_sum_le weight polynomial N (degree + 1) modulus lower upper
    numerator delta hlower hupper (by positivity)
  intro residue endpoint hendpoint
  exact hestimate N hN polynomial hpolynomial modulus hmodulus residue lower endpoint hlower
    hendpoint weight hweight

end

end GelfondSarnak.GRH
