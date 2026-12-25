import GelfondSarnak.Automata.PolynomialDerivativeCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# A linear derivative cutoff and its quantitative density

The interpolation threshold is chosen only once, at residue precision
one. Increasing the precision by one increases the derivative cutoff by
the actual degree of the derivative. This gives a uniform geometric
bound rather than only the successive qualitative limit.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:z1-pull. The exact interpolation quotient at the
linear cutoff is the original precision-one quotient. -/
theorem prime_power_linear_cutoff_identity (prime cutoff degree precision : ℕ)
    (hprime : 0 < prime) :
    (prime : ℚ) ^ (-((cutoff + degree * (precision - 1) : ℕ) : ℤ)) /
        ((prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ degree =
      (prime : ℚ) ^ (-(cutoff : ℤ)) := by
  have hp : (prime : ℚ) ≠ 0 := by exact_mod_cast hprime.ne'
  simp only [zpow_neg, zpow_natCast, inv_pow]
  have hpow : (prime : ℚ) ^ (cutoff + degree * (precision - 1)) =
      (prime : ℚ) ^ cutoff * ((prime : ℚ) ^ (precision - 1)) ^ degree := by
    rw [pow_add, ← pow_mul, Nat.mul_comm degree]
  rw [hpow]
  field_simp

/-- Paper: b:z1-pull. A single cutoff constant supplies the
interpolation threshold at every later precision, uniformly over all
prime divisors of the fixed digit base. -/
theorem exists_linear_derivative_threshold (polynomial : Polynomial ℤ) (base : ℕ)
    (hderivative : polynomial.derivative ≠ 0) :
    ∃ cutoff : ℕ, ∀ precision : ℕ, ∀ prime ∈ base.primeFactors,
      (prime : ℚ) ^ (-((cutoff + polynomial.derivative.natDegree * (precision - 1) : ℕ) : ℤ)) /
          ((prime : ℚ) ^ (-((precision - 1 : ℕ) : ℤ))) ^ polynomial.derivative.natDegree <
        padicNorm prime (polynomial.derivative.leadingCoeff : ℚ) := by
  have hcoefficient : polynomial.derivative.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hderivative
  have hex (prime : base.primeFactors) :=
    prime_power_interpolation_threshold_eventually prime.val polynomial.derivative.natDegree
      1 (Nat.prime_of_mem_primeFactors prime.2) polynomial.derivative.leadingCoeff hcoefficient
  let localCutoff : base.primeFactors → ℕ := fun prime => Classical.choose (hex prime)
  let cutoff : ℕ := Finset.univ.sup localCutoff
  refine ⟨cutoff, ?_⟩
  intro precision prime hprime
  rw [prime_power_linear_cutoff_identity prime cutoff polynomial.derivative.natDegree
    precision (Nat.prime_of_mem_primeFactors hprime).pos]
  have h := Classical.choose_spec (hex ⟨prime, hprime⟩) cutoff
    (Finset.le_sup (f := localCutoff) (Finset.mem_univ (⟨prime, hprime⟩ : base.primeFactors)))
  simpa only [Nat.sub_self, Nat.cast_zero, neg_zero, zpow_zero, one_pow, div_one] using h

/-- Paper: b:z1-pull. At the actual linear cutoff the bad
derivative inputs have a uniform geometric density in the residue
precision, including the constant-derivative case. -/
theorem bad_derivative_fraction_linear_rate (polynomial : Polynomial ℤ)
    (base : ℕ) (hbase : 0 < base) (hderivative : polynomial.derivative ≠ 0) :
    ∃ cutoff : ℕ, ∀ precision length : ℕ, 1 ≤ precision → precision ≤ length →
      (Fintype.card {n : Fin (base ^ length) //
        ¬ HasGoodDerivative polynomial base
          (cutoff + polynomial.derivative.natDegree * (precision - 1)) (n.val : ℤ)} : ℝ) /
          (base : ℝ) ^ length ≤
        (polynomial.derivative.natDegree : ℝ) * (base.primeFactors.card : ℝ) *
          (1 / 2 : ℝ) ^ precision := by
  obtain ⟨cutoff, hcutoff⟩ := exists_linear_derivative_threshold polynomial base hderivative
  refine ⟨cutoff, ?_⟩
  intro precision length hprecision hlength
  have hcount := bad_derivative_card_le polynomial base
    (cutoff + polynomial.derivative.natDegree * (precision - 1)) precision length
    hprecision hlength (hcutoff precision)
  have hcountReal : (Fintype.card {n : Fin (base ^ length) //
      ¬ HasGoodDerivative polynomial base
        (cutoff + polynomial.derivative.natDegree * (precision - 1)) (n.val : ℤ)} : ℝ) ≤
      ∑ prime ∈ base.primeFactors,
        (polynomial.derivative.natDegree : ℝ) * ((base ^ length / prime ^ precision : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hquotient (prime : ℕ) (hprime : prime ∈ base.primeFactors) :
      ((base ^ length / prime ^ precision : ℕ) : ℝ) =
        (base : ℝ) ^ length / (prime : ℝ) ^ precision := by
    have hdivides : prime ^ precision ∣ base ^ length :=
      (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hprime) precision).trans
        (pow_dvd_pow base hlength)
    rw [Nat.cast_div_charZero hdivides, Nat.cast_pow, Nat.cast_pow]
  have hb : (0 : ℝ) < base := by exact_mod_cast hbase
  have hcancel (prime : ℕ) (hprime : prime ∈ base.primeFactors) :
      ((polynomial.derivative.natDegree : ℝ) *
        ((base ^ length / prime ^ precision : ℕ) : ℝ)) / (base : ℝ) ^ length =
          (polynomial.derivative.natDegree : ℝ) * ((prime : ℝ)⁻¹) ^ precision := by
    rw [hquotient prime hprime, inv_pow]
    field_simp [pow_ne_zero length hb.ne']
  calc
    _ ≤ (∑ prime ∈ base.primeFactors,
        (polynomial.derivative.natDegree : ℝ) * ((base ^ length / prime ^ precision : ℕ) : ℝ)) /
          (base : ℝ) ^ length :=
      div_le_div_of_nonneg_right hcountReal (pow_pos hb length).le
    _ = ∑ prime ∈ base.primeFactors,
        (polynomial.derivative.natDegree : ℝ) * ((prime : ℝ)⁻¹) ^ precision := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro prime hprime
      simpa only [div_eq_mul_inv] using hcancel prime hprime
    _ ≤ ∑ _prime ∈ base.primeFactors,
        (polynomial.derivative.natDegree : ℝ) * (1 / 2 : ℝ) ^ precision := by
      apply Finset.sum_le_sum
      intro prime hprime
      have hp : (2 : ℝ) ≤ prime := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hprime).two_le
      have hinv : (prime : ℝ)⁻¹ ≤ 1 / 2 := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv precision) (Nat.cast_nonneg _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end
end GelfondSarnak.Automata
