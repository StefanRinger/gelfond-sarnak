import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic

/-!
# Arithmetic reduction of nonunit progressions

Factoring the fixed gcd with the modulus reduces Liouville directly.
For Mobius the same factorization has an exact unit-support indicator;
this indicator is forced by squarefreeness, not assumed as an input.
-/

set_option autoImplicit false

open scoped ArithmeticFunction.Moebius

namespace GelfondSarnak.GRH

/-- Paper: a:grh-progression. The gcd with the modulus is constant
on each residue class, including nonunit classes. -/
theorem gcd_eq_of_natCast_eq {modulus left right : ℕ}
    (heq : (left : ZMod modulus) = (right : ZMod modulus)) :
    Nat.gcd left modulus = Nat.gcd right modulus :=
  ((ZMod.natCast_eq_natCast_iff left right modulus).mp heq).gcd_eq

/-- Paper: a:grh-progression. A residue class has one fixed arithmetic gcd. -/
theorem gcd_eq_residue_gcd {modulus : ℕ} [NeZero modulus] (residue : ZMod modulus)
    {n : ℕ} (hn : (n : ZMod modulus) = residue) :
    Nat.gcd n modulus = Nat.gcd residue.val modulus := by
  apply gcd_eq_of_natCast_eq
  simpa only [ZMod.natCast_zmod_val] using hn

/-- Paper: a:grh-progression. A nonzero Mobius term forces the
quotient by its gcd with the modulus to lie in the unit group. -/
theorem coprime_quotient_of_moebius_ne_zero {modulus n : ℕ} (hmodulus : modulus ≠ 0)
    (hn : μ n ≠ 0) : Nat.Coprime (n / Nat.gcd n modulus) modulus :=
  Nat.coprime_div_gcd_of_squarefree
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hn) hmodulus

/-- Paper: a:grh-progression. Exact Mobius reduction, with its
necessary unit-support indicator explicitly present. -/
theorem moebius_gcd_factor (modulus n : ℕ) (hmodulus : modulus ≠ 0) :
    μ n = μ (Nat.gcd n modulus) * μ (n / Nat.gcd n modulus) *
      (if Nat.Coprime (n / Nat.gcd n modulus) modulus then 1 else 0) := by
  by_cases hcoprime : Nat.Coprime (n / Nat.gcd n modulus) modulus
  · rw [if_pos hcoprime, mul_one]
    have hfactorCoprime : Nat.Coprime (Nat.gcd n modulus) (n / Nat.gcd n modulus) :=
      (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right n modulus) hcoprime).symm
    calc
      μ n = μ (Nat.gcd n modulus * (n / Nat.gcd n modulus)) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n modulus)]
      _ = _ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hfactorCoprime
  · rw [if_neg hcoprime, mul_zero]
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      (fun hsquare => hcoprime (Nat.coprime_div_gcd_of_squarefree hsquare hmodulus))

/-- Paper: a:grh-progression. Liouville factors across every divisor,
without a coprimality condition. -/
theorem liouville_divisor_factor {divisor n : ℕ} (hdivisor : divisor ∣ n) :
    ArithmeticFunction.liouville n =
      ArithmeticFunction.liouville divisor * ArithmeticFunction.liouville (n / divisor) := by
  rw [← ArithmeticFunction.liouville_apply_mul, Nat.mul_div_cancel' hdivisor]

/-- Paper: a:grh-progression. The Liouville factorization applies to
the fixed gcd on any residue class. -/
theorem liouville_gcd_factor (modulus n : ℕ) :
    ArithmeticFunction.liouville n = ArithmeticFunction.liouville (Nat.gcd n modulus) *
      ArithmeticFunction.liouville (n / Nat.gcd n modulus) :=
  liouville_divisor_factor (Nat.gcd_dvd_left n modulus)

end GelfondSarnak.GRH
