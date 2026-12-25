import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Tactic.Linarith

/-!
# Polynomial separation inside a low-digit cylinder

The exact Taylor identity separates two inputs in one residue cylinder.
Only elementary integer divisibility is used: a good derivative produces
a factor coprime to the base, which can be cancelled from every power.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open Polynomial

/-- Paper: thm:automatic-prime. A nonzero residue modulo a prime is
coprime to that prime over the integers. -/
theorem int_isCoprime_prime_of_not_dvd (prime : ℕ) (hprime : prime.Prime)
    (value : ℤ) (hvalue : ¬ (prime : ℤ) ∣ value) :
    IsCoprime value (prime : ℤ) := by
  have hnat : ¬ prime ∣ value.natAbs := by rwa [← Int.natCast_dvd]
  have hcoprime : value.natAbs.Coprime prime :=
    (hprime.coprime_iff_not_dvd.mpr hnat).symm
  exact hcoprime.isCoprime.of_isCoprime_of_dvd_left Int.dvd_natAbs_self

/-- Paper: thm:automatic-prime. Failure of divisibility by `p^h`
provides the exact smaller prime power in the derivative, without any
convention for the valuation of zero. -/
theorem exists_prime_power_factor_of_not_dvd (prime : ℕ) (hprime : prime.Prime)
    (height : ℕ) (value : ℤ) (hvalue : ¬ (prime : ℤ) ^ height ∣ value) :
    ∃ valuation : ℕ, valuation < height ∧ ∃ coefficient : ℤ,
      value = (prime : ℤ) ^ valuation * coefficient ∧
        IsCoprime coefficient (prime : ℤ) := by
  induction height generalizing value with
  | zero => exact (hvalue (by simp)).elim
  | succ height ih =>
      by_cases hdivides : (prime : ℤ) ∣ value
      · obtain ⟨quotient, rfl⟩ := hdivides
        have hquotient : ¬ (prime : ℤ) ^ height ∣ quotient := by
          intro h
          apply hvalue
          simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
            mul_dvd_mul_left (prime : ℤ) h
        obtain ⟨valuation, hvaluation, coefficient, hcoefficient, hcoprime⟩ :=
          ih quotient hquotient
        refine ⟨valuation + 1, Nat.succ_lt_succ hvaluation, coefficient, ?_, hcoprime⟩
        rw [hcoefficient, pow_succ]
        ring
      · exact ⟨0, Nat.succ_pos _, value, by simp,
          int_isCoprime_prime_of_not_dvd prime hprime value hdivides⟩

/-- Paper: thm:automatic-prime. On a cylinder finer than the derivative
valuation, the polynomial difference has the same extra prime power as
the derivative; its remaining factor is coprime to the base. -/
theorem polynomial_difference_factor (polynomial : Polynomial ℤ)
    (base : ℤ) (height valuation : ℕ) (x y coefficient : ℤ)
    (hvaluation : valuation < height)
    (hderivative : polynomial.derivative.eval y = base ^ valuation * coefficient)
    (hcoprime : IsCoprime coefficient base) (hcongruence : base ^ height ∣ x - y) :
    ∃ factor : ℤ, IsCoprime factor base ∧
      polynomial.eval x - polynomial.eval y = (x - y) * base ^ valuation * factor := by
  obtain ⟨t, ht⟩ := hcongruence
  obtain ⟨remainder, hremainder⟩ :=
    polynomial.exists_mul_sq_add_linear_part_eq_eval_add y (x - y)
  have hxy : y + (x - y) = x := by ring
  rw [hxy, hderivative] at hremainder
  have hsplit : base ^ height = base ^ valuation * base * base ^ (height - valuation - 1) := by
    have he : height = valuation + 1 + (height - valuation - 1) := by omega
    conv_lhs => rw [he]
    rw [pow_add, pow_add, pow_one]
  let factor : ℤ := coefficient + base * (base ^ (height - valuation - 1) * t * remainder)
  refine ⟨factor, hcoprime.add_mul_left_left _, ?_⟩
  calc
    _ = remainder * (x - y) ^ 2 + base ^ valuation * coefficient * (x - y) := by
      linarith
    _ = _ := by dsimp [factor]; rw [ht, hsplit]; ring

/-- Paper: thm:automatic-prime. A congruence between polynomial values
on one derivative-good cylinder forces a stronger congruence between
the inputs. This is the finite lifting estimate used in each fibre. -/
theorem prime_power_dvd_input_of_polynomial_congruence (polynomial : Polynomial ℤ)
    (base : ℤ) (height valuation exponent : ℕ) (x y coefficient : ℤ)
    (hbase : base ≠ 0) (hvaluation : valuation < height)
    (hderivative : polynomial.derivative.eval y = base ^ valuation * coefficient)
    (hcoprime : IsCoprime coefficient base) (hinput : base ^ height ∣ x - y)
    (houtput : base ^ (valuation + exponent) ∣ polynomial.eval x - polynomial.eval y) :
    base ^ exponent ∣ x - y := by
  obtain ⟨factor, hfactor, hidentity⟩ := polynomial_difference_factor polynomial base height
    valuation x y coefficient hvaluation hderivative hcoprime hinput
  rw [hidentity, pow_add] at houtput
  have hcancel : base ^ exponent ∣ (x - y) * factor := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero valuation hbase)).mp
    simpa [mul_assoc, mul_comm, mul_left_comm] using houtput
  exact hfactor.symm.pow_left.dvd_of_dvd_mul_right hcancel

/-- Paper: thm:automatic-prime. The lifting estimate can be stated
directly with the actual bad-derivative test from the paper. -/
theorem good_derivative_prime_power_separation (polynomial : Polynomial ℤ)
    (prime height exponent : ℕ) (hprime : prime.Prime) (x y : ℤ)
    (hgood : ¬ (prime : ℤ) ^ height ∣ polynomial.derivative.eval y)
    (hinput : (prime : ℤ) ^ height ∣ x - y)
    (houtput : (prime : ℤ) ^ (height + exponent) ∣
      polynomial.eval x - polynomial.eval y) :
    (prime : ℤ) ^ exponent ∣ x - y := by
  obtain ⟨valuation, hvaluation, coefficient, hderivative, hcoprime⟩ :=
    exists_prime_power_factor_of_not_dvd prime hprime height
      (polynomial.derivative.eval y) hgood
  apply prime_power_dvd_input_of_polynomial_congruence polynomial (prime : ℤ) height valuation
    exponent x y coefficient (by exact_mod_cast hprime.ne_zero) hvaluation hderivative hcoprime hinput
  exact (pow_dvd_pow _ (Nat.add_le_add_right hvaluation.le exponent)).trans houtput


/-- Paper: thm:automatic-prime. Goodness means the actual derivative
avoids the bad prime-power class for every prime dividing the digit base. -/
def HasGoodDerivative (polynomial : Polynomial ℤ) (base height : ℕ) (input : ℤ) : Prop :=
  ∀ prime ∈ base.primeFactors, ¬ (prime : ℤ) ^ height ∣ polynomial.derivative.eval input

/-- Paper: thm:automatic-prime. Combining the prime-power separations loses at most `height`
base digits. -/
theorem good_derivative_base_power_separation (polynomial : Polynomial ℤ)
    (base height length : ℕ) (hbase : 0 < base) (hlength : height ≤ length)
    (x y : ℤ) (hgood : HasGoodDerivative polynomial base height y)
    (hinput : (base : ℤ) ^ height ∣ x - y)
    (houtput : (base : ℤ) ^ length ∣ polynomial.eval x - polynomial.eval y) :
    (base : ℤ) ^ (length - height) ∣ x - y := by
  rw [← Nat.cast_pow, Int.natCast_dvd]
  by_cases hzero : (x - y).natAbs = 0
  · simp [hzero]
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hbase.ne') hzero).mp
  intro prime
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hvaluation : base.factorization prime = 0
  · simp [hvaluation]
  have hmem : prime ∈ base.primeFactors := by
    simpa only [Nat.support_factorization] using
      (Finsupp.mem_support_iff.mpr hvaluation : prime ∈ base.factorization.support)
  obtain ⟨hprime, hdivides, _⟩ := Nat.mem_primeFactors.mp hmem
  have hvalPositive : 1 ≤ base.factorization prime := Nat.one_le_iff_ne_zero.mpr hvaluation
  have hlocalInput : (prime : ℤ) ^ height ∣ x - y :=
    (pow_dvd_pow_of_dvd (by exact_mod_cast hdivides) height).trans hinput
  have hpowerDivides : prime ^ base.factorization prime ∣ base :=
    (hprime.pow_dvd_iff_le_factorization hbase.ne').mpr le_rfl
  have hlocalOutput : (prime : ℤ) ^ (length * base.factorization prime) ∣
      polynomial.eval x - polynomial.eval y := by
    have h := pow_dvd_pow_of_dvd (show (prime : ℤ) ^ base.factorization prime ∣ (base : ℤ) by
      exact_mod_cast hpowerDivides) length
    rw [← pow_mul, Nat.mul_comm] at h
    exact h.trans houtput
  have hexponents : height + (length - height) * base.factorization prime ≤
      length * base.factorization prime := by
    have hbound := Nat.mul_le_mul_left height hvalPositive
    have hsplit : (length - height) * base.factorization prime +
        height * base.factorization prime = length * base.factorization prime := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hlength]
    omega
  have hseparation := good_derivative_prime_power_separation polynomial prime height
    ((length - height) * base.factorization prime) hprime x y (hgood prime hmem) hlocalInput
    ((pow_dvd_pow (prime : ℤ) hexponents).trans hlocalOutput)
  apply (hprime.pow_dvd_iff_le_factorization hzero).mp
  rw [← Int.natCast_dvd, Nat.cast_pow]
  exact hseparation

end GelfondSarnak.Automata
