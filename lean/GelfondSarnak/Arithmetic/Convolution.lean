import GelfondSarnak.Targets.Common
import Mathlib.Algebra.BigOperators.Fin

/-! Exact arithmetic weight identities and real-cutoff decompositions. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

variable {R : Type*} [CommRing R]

/-- The part of an arithmetic function supported at integers at most a real cutoff. -/
def lowerPart (cutoff : ℝ) (f : ArithmeticFunction R) : ArithmeticFunction R where
  toFun n := if (n : ℝ) ≤ cutoff then f n else 0
  map_zero' := by split_ifs <;> simp

/-- The complementary part, with a strict lower support cutoff. -/
def upperPart (cutoff : ℝ) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  f - lowerPart cutoff f

@[simp] theorem lowerPart_apply (cutoff : ℝ) (f : ArithmeticFunction R) (n : ℕ) :
    lowerPart cutoff f n = if (n : ℝ) ≤ cutoff then f n else 0 := rfl

@[simp] theorem upperPart_apply (cutoff : ℝ) (f : ArithmeticFunction R) (n : ℕ) :
    upperPart cutoff f n = if cutoff < (n : ℝ) then f n else 0 := by
  simp only [upperPart, sub_eq_add_neg, ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply, lowerPart_apply]
  by_cases hn : (n : ℝ) ≤ cutoff
  · simp [hn, not_lt.mpr hn]
  · simp [hn, lt_of_not_ge hn]

@[simp] theorem lowerPart_add_upperPart (cutoff : ℝ) (f : ArithmeticFunction R) :
    lowerPart cutoff f + upperPart cutoff f = f := by
  unfold upperPart
  abel

@[simp] theorem lowerPart_eq_zero_of_lt (cutoff : ℝ) (f : ArithmeticFunction R)
    (n : ℕ) (hn : cutoff < (n : ℝ)) : lowerPart cutoff f n = 0 := by
  simp [not_le.mpr hn]

@[simp] theorem upperPart_eq_zero_of_le (cutoff : ℝ) (f : ArithmeticFunction R)
    (n : ℕ) (hn : (n : ℝ) ≤ cutoff) : upperPart cutoff f n = 0 := by
  simp [not_lt.mpr hn]

/-- Paper: a:glob-convolution-identity.
The exact identity before discarding the low-support endpoint term. -/
theorem truncated_convolution_identity (cutoff : ℝ) (h : ArithmeticFunction R) :
    h = lowerPart cutoff (ArithmeticFunction.moebius : ArithmeticFunction R) *
          ((ArithmeticFunction.zeta : ArithmeticFunction R) * h) -
        (lowerPart cutoff (ArithmeticFunction.moebius : ArithmeticFunction R) *
          lowerPart cutoff h) * (ArithmeticFunction.zeta : ArithmeticFunction R) +
        (upperPart cutoff (ArithmeticFunction.moebius : ArithmeticFunction R) *
          (ArithmeticFunction.zeta : ArithmeticFunction R)) * upperPart cutoff h +
        lowerPart cutoff h := by
  have hinverse : (ArithmeticFunction.moebius : ArithmeticFunction R) *
      (ArithmeticFunction.zeta : ArithmeticFunction R) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  unfold upperPart
  calc
    h = ((ArithmeticFunction.moebius : ArithmeticFunction R) *
        (ArithmeticFunction.zeta : ArithmeticFunction R)) * h -
        ((ArithmeticFunction.moebius : ArithmeticFunction R) *
          (ArithmeticFunction.zeta : ArithmeticFunction R)) * lowerPart cutoff h +
        lowerPart cutoff h := by rw [hinverse]; ring
    _ = _ := by ring

/-- Paper: a:glob-convolution-identity.
The paper's exact three-term decomposition holds at every integer above the cutoff. -/
theorem truncated_convolution_identity_apply (cutoff : ℝ) (h : ArithmeticFunction R)
    (n : ℕ) (hn : cutoff < (n : ℝ)) :
    h n = (lowerPart cutoff (ArithmeticFunction.moebius : ArithmeticFunction R) *
          ((ArithmeticFunction.zeta : ArithmeticFunction R) * h)) n -
        ((lowerPart cutoff (ArithmeticFunction.moebius : ArithmeticFunction R) *
          lowerPart cutoff h) * (ArithmeticFunction.zeta : ArithmeticFunction R)) n +
        ((upperPart cutoff (ArithmeticFunction.moebius : ArithmeticFunction R) *
          (ArithmeticFunction.zeta : ArithmeticFunction R)) * upperPart cutoff h) n := by
  have hidentity := congrArg (fun f : ArithmeticFunction R => f n)
    (truncated_convolution_identity cutoff h)
  simpa only [ArithmeticFunction.add_apply, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    lowerPart_eq_zero_of_lt cutoff h n hn, add_zero] using hidentity

/-- A convolution of two low parts has support below the product cutoff. -/
theorem lowerPart_mul_eq_zero_above (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (f g : ArithmeticFunction R) (n : ℕ) (hn : U * V < (n : ℝ)) :
    (lowerPart U f * lowerPart V g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro pair hpair
  have heq : pair.1 * pair.2 = n := (Nat.mem_divisorsAntidiagonal.mp hpair).1
  by_cases hfirst : (pair.1 : ℝ) ≤ U
  · have hsecond : V < (pair.2 : ℝ) := by
      by_contra hnot
      have hprod := mul_le_mul hfirst (le_of_not_gt hnot) (Nat.cast_nonneg pair.2) hU
      have hcast : (pair.1 : ℝ) * (pair.2 : ℝ) = (n : ℝ) := by exact_mod_cast heq
      linarith
    simp [lowerPart_eq_zero_of_lt V g pair.2 hsecond]
  · simp [lowerPart_apply, hfirst]

/-- Convolution preserves the lower support bound of a high part. -/
theorem upperPart_mul_eq_zero_below (U : ℝ) (f g : ArithmeticFunction R)
    (n : ℕ) (hn : (n : ℝ) ≤ U) : (upperPart U f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro pair hpair
  have hdiv := Nat.fst_mem_divisors_of_mem_antidiagonal hpair
  have hle : pair.1 ≤ n := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hdiv)) (Nat.dvd_of_mem_divisors hdiv)
  have hreal : (pair.1 : ℝ) ≤ U := (by exact_mod_cast hle : (pair.1 : ℝ) ≤ (n : ℝ)).trans hn
  simp [upperPart_eq_zero_of_le U f pair.1 hreal]

/-- Paper: a:weight-transfer. The Mobius convolution identity. -/
theorem zeta_convolve_moebius :
    (ArithmeticFunction.zeta : ArithmeticFunction R) *
      (ArithmeticFunction.moebius : ArithmeticFunction R) = 1 :=
  ArithmeticFunction.coe_zeta_mul_coe_moebius

/-- Paper: a:weight-transfer. The Mangoldt convolution identity. -/
theorem zeta_convolve_vonMangoldt :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt =
      ArithmeticFunction.log := ArithmeticFunction.zeta_mul_vonMangoldt

/-- The Liouville divisor sum at a prime power is the parity indicator. -/
theorem zeta_convolve_liouville_prime_pow (p k : ℕ) (hp : p.Prime) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * ArithmeticFunction.liouville) (p ^ k) =
      if Even k then 1 else 0 := by
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [ArithmeticFunction.liouville_apply (pow_ne_zero _ hp.ne_zero),
    ArithmeticFunction.cardFactors_apply_prime_pow hp]
  simpa only [Fin.sum_univ_eq_sum_range, Nat.even_add_one, ite_not] using
    Fin.sum_neg_one_pow ℤ (k + 1)

/-- The positive-square indicator, with the arithmetic-function value zero at zero. -/
def squareIndicator : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else if IsSquare n then 1 else 0
  map_zero' := by simp

/-- Paper: a:weight-transfer.
The Liouville convolution is exactly the positive-square indicator. -/
theorem zeta_convolve_liouville :
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * ArithmeticFunction.liouville =
      squareIndicator := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  have hmult : (((ArithmeticFunction.zeta : ArithmeticFunction ℤ) *
      ArithmeticFunction.liouville)).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast.mul
      ArithmeticFunction.isMultiplicative_liouville
  rw [hmult.multiplicative_factorization _ hn]
  change (∏ p ∈ n.factorization.support,
    ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * ArithmeticFunction.liouville)
      (p ^ n.factorization p)) = _
  have hterms : ∀ p ∈ n.factorization.support,
      ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * ArithmeticFunction.liouville)
        (p ^ n.factorization p) = if Even (n.factorization p) then 1 else 0 := by
    intro p hp
    exact zeta_convolve_liouville_prime_pow p _ (Nat.prime_of_mem_primeFactors hp)
  rw [Finset.prod_congr rfl hterms]
  change _ = if n = 0 then 0 else if IsSquare n then 1 else 0
  rw [ite_eq_right hn]
  by_cases hsquare : IsSquare n
  · have heven := Nat.isSquare_iff_even_factorization.mp hsquare
    rw [ite_eq_left hsquare]
    apply Finset.prod_eq_one
    intro p hp
    simp [heven p (Nat.prime_of_mem_primeFactors hp)]
  · have hnot := mt Nat.isSquare_iff_even_factorization.mpr hsquare
    push_neg at hnot
    obtain ⟨p, hp, hodd⟩ := hnot
    have hmem : p ∈ n.factorization.support := by
      apply Finsupp.mem_support_iff.mpr
      intro hzero
      exact hodd (by rw [hzero]; simp)
    rw [ite_eq_right hsquare]
    apply Finset.prod_eq_zero hmem
    simp [hodd]

/-- The Mobius values are uniformly bounded, including at zero. -/
theorem norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  norm_cast
  exact ArithmeticFunction.abs_moebius_le_one

/-- The Liouville values are uniformly bounded, including at zero. -/
theorem norm_liouville_le_one (n : ℕ) : ‖(ArithmeticFunction.liouville n : ℂ)‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n; simp
  rw [ArithmeticFunction.liouville_apply hn]
  norm_cast
  simp

end
end Arithmetic
end GelfondSarnak
