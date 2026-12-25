import GelfondSarnak.GRH.Targets
import GelfondSarnak.Arithmetic.Convolution
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Degree zero of the polynomial-phase induction

The progression lemma controls small moduli. For all larger moduli,
the elementary count of a residue class supplies the same power saving.
Thus the base case already has the full arbitrary-modulus quantifiers.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section

/-- Paper: a:polynomial-twist. Both signed weights have modulus at most
one, including the value at zero. -/
theorem signedWeight_norm_le_one (weight : Targets.ArithmeticWeight)
    (hweight : IsSignedWeight weight) (n : ℕ) :
    ‖(weight.value n : ℂ)‖ ≤ 1 := by
  rcases hweight with rfl | rfl
  · simpa [Targets.ArithmeticWeight.value] using Arithmetic.norm_moebius_le_one n
  · simpa [Targets.ArithmeticWeight.value] using Arithmetic.norm_liouville_le_one n

/-- Paper: a:grh-progression and a:polynomial-twist. The signed weights
have zero progression main term, also in nonunit residue classes. -/
theorem signedWeight_mainTerm_eq_zero (weight : Targets.ArithmeticWeight)
    (hweight : IsSignedWeight weight) (lower upper modulus : ℕ)
    (residue : ZMod modulus) :
    progressionMainTerm weight lower upper modulus residue = 0 := by
  rcases hweight with rfl | rfl <;> simp [progressionMainTerm]

/-- Paper: a:polynomial-twist. A residue class below `N` contains at most
`N / modulus + 1` points, without any coprimality assumption. -/
theorem residueClass_card_le (lower upper N modulus : ℕ) [NeZero modulus]
    (hupper : upper ≤ N) (residue : ZMod modulus) :
    ((Finset.Icc lower upper).filter
      (fun n : ℕ => (n : ZMod modulus) = residue)).card ≤ N / modulus + 1 := by
  classical
  let indices := (Finset.Icc lower upper).filter
    (fun n : ℕ => (n : ZMod modulus) = residue)
  have hmap : Set.MapsTo (fun n => n / modulus) (indices : Set ℕ)
      (Finset.range (N / modulus + 1)) := by
    intro n hn
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hn'.trans hupper)))
  have hinj : (indices : Set ℕ).InjOn (fun n => n / modulus) := by
    intro n hn k hk hquotient
    change n / modulus = k / modulus at hquotient
    have hresidue : (n : ZMod modulus) = (k : ZMod modulus) :=
      (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hk).2.symm
    have hremainder : n % modulus = k % modulus := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hresidue
    have hn' := Nat.mod_add_div n modulus
    have hk' := Nat.mod_add_div k modulus
    rw [hremainder, hquotient] at hn'
    exact hn'.symm.trans hk'
  simpa only [Finset.card_range] using
    Finset.card_le_card_of_injOn (fun n => n / modulus) hmap hinj

/-- Paper: a:polynomial-twist. The elementary signed progression bound
is uniform in the residue and in both interval endpoints. -/
theorem signedWeight_progression_trivial (weight : Targets.ArithmeticWeight)
    (hweight : IsSignedWeight weight) (lower upper N modulus : ℕ) [NeZero modulus]
    (hupper : upper ≤ N) (residue : ZMod modulus) :
    ‖progressionSum weight lower upper modulus residue‖ ≤
      (N : ℝ) / (modulus : ℝ) + 1 := by
  classical
  unfold progressionSum
  calc
    _ ≤ ∑ _n ∈ (Finset.Icc lower upper).filter
        (fun n : ℕ => (n : ZMod modulus) = residue), (1 : ℝ) := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun n hn => signedWeight_norm_le_one weight hweight n)
    _ = (((Finset.Icc lower upper).filter
        (fun n : ℕ => (n : ZMod modulus) = residue)).card : ℝ) := by simp
    _ ≤ ((N / modulus + 1 : ℕ) : ℝ) := by
      exact_mod_cast residueClass_card_le lower upper N modulus hupper residue
    _ ≤ _ := by
      simp only [Nat.cast_add, Nat.cast_one]
      have hdivision : ((N / modulus : ℕ) : ℝ) ≤ (N : ℝ) / (modulus : ℝ) := Nat.cast_div_le
      exact add_le_add hdivision le_rfl

/-- Paper: a:polynomial-twist. A degree-zero real polynomial only
multiplies the signed progression sum by a complex unit. -/
theorem constant_polynomial_progression_norm (weight : Targets.ArithmeticWeight)
    (polynomial : Polynomial ℝ) (hpolynomial : polynomial.natDegree ≤ 0)
    (lower upper modulus : ℕ) (residue : ZMod modulus) :
    ‖polynomialProgressionSum weight polynomial lower upper modulus residue‖ =
      ‖progressionSum weight lower upper modulus residue‖ := by
  classical
  have hconstant := Polynomial.eq_C_of_natDegree_le_zero hpolynomial
  unfold polynomialProgressionSum progressionSum
  rw [hconstant]
  simp only [Polynomial.eval_C, ← Finset.sum_mul, norm_mul, norm_e, mul_one]

/-- Paper: a:polynomial-twist, degree-zero base case. The full fixed-
exponent progression lemma implies the bound for arbitrary moduli; large
moduli are handled by counting, so there is no hidden modulus restriction. -/
theorem polynomialTwistEstimate_zero_of_progression
    (hprogression : ProgressionEstimate) : PolynomialTwistEstimate 0 := by
  obtain ⟨C, hC, hestimate⟩ := hprogression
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
      (by exact_mod_cast hupper) weight (Or.inl hweight)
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
