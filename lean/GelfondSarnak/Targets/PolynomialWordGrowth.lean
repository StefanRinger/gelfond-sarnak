module

public import GelfondSarnak.Foundation.Tactics
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! # Actual polynomial pattern bounds grow slower than the word alphabet

The comparison is a numerical consequence of the pinned Mathlib
polynomial/geometric limit. It assumes no estimate for the number of
words or sign patterns. All constants and the output modulus are fixed
before the word length tends to infinity.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GelfondSarnak.Targets

private theorem eventually_nat_monomial_lt_geometric (constant exponent modulus : ℕ)
    (hmodulus : 2 ≤ modulus) :
    ∀ᶠ length : ℕ in atTop, constant * length ^ exponent < modulus ^ length := by
  have hbase : (1 : ℝ) < modulus := by exact_mod_cast (show 1 < modulus by omega)
  have hlimit : Tendsto
      (fun length : ℕ => (constant : ℝ) * ((length : ℝ) ^ exponent / (modulus : ℝ) ^ length))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt exponent hbase).const_mul (constant : ℝ)
  filter_upwards [hlimit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with length hlength
  have hpositive : 0 < (modulus : ℝ) ^ length := pow_pos (by linarith) _
  have hquotient : ((constant : ℝ) * (length : ℝ) ^ exponent) /
      (modulus : ℝ) ^ length < 1 := by
    simpa only [mul_div_assoc] using hlength
  have hreal : (constant : ℝ) * (length : ℝ) ^ exponent < (modulus : ℝ) ^ length := by
    simpa only [one_mul] using (div_lt_iff₀ hpositive).mp hquotient
  exact_mod_cast hreal

/-- Paper: b:cons-few-words.
Every actual fixed natural monomial in length+1 is eventually smaller
than the full word alphabet of any fixed modulus at least two. -/
theorem eventually_nat_shifted_monomial_lt_geometric (constant exponent modulus : ℕ)
    (hmodulus : 2 ≤ modulus) :
    ∀ᶠ length : ℕ in atTop, constant * (length + 1) ^ exponent < modulus ^ length := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_nat_monomial_lt_geometric (constant * 2 ^ exponent) exponent modulus hmodulus]
      with length hlength hbound
  have hlinear : length + 1 ≤ 2 * length := by omega
  have hpower : (length + 1) ^ exponent ≤ (2 * length) ^ exponent :=
    pow_le_pow_left₀ (Nat.zero_le _) hlinear exponent
  calc
    _ ≤ constant * (2 * length) ^ exponent := Nat.mul_le_mul_left constant hpower
    _ = (constant * 2 ^ exponent) * length ^ exponent := by rw [mul_pow]; ring
    _ < _ := hbound

/-- Paper: b:cons-few-words.
The explicit original integer-level pattern expression has a fixed
polynomial cap. This is an inequality of actual natural numbers only. -/
theorem polynomialWordPatternBound_le_monomial (modulus degree length : ℕ) :
    (2 * (length * (modulus * (degree + 1) * (length + 1) ^ degree + 2)) + 1) ^
        (degree + 1) ≤
      (2 * modulus * (degree + 1) + 5) ^ (degree + 1) *
        (length + 1) ^ ((degree + 1) * (degree + 1)) := by
  have hpower : 1 ≤ (length + 1) ^ degree := one_le_pow₀ (by omega)
  have hlinear : length + 1 ≤ (length + 1) ^ (degree + 1) := by
    simpa only [one_mul, pow_succ] using Nat.mul_le_mul_right (length + 1) hpower
  have hmain : length * (modulus * (degree + 1) * (length + 1) ^ degree) ≤
      modulus * (degree + 1) * (length + 1) ^ (degree + 1) := by
    calc
      _ = (modulus * (degree + 1)) * ((length + 1) ^ degree * length) := by ring
      _ ≤ (modulus * (degree + 1)) * ((length + 1) ^ degree * (length + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ length))
      _ = _ := by rw [pow_succ]
  have hrest : 4 * length + 1 ≤ 5 * (length + 1) ^ (degree + 1) := by omega
  have hbase : 2 * (length * (modulus * (degree + 1) * (length + 1) ^ degree + 2)) + 1 ≤
      (2 * modulus * (degree + 1) + 5) * (length + 1) ^ (degree + 1) := by
    nlinarith [hmain, hrest]
  calc
    _ ≤ ((2 * modulus * (degree + 1) + 5) * (length + 1) ^ (degree + 1)) ^ (degree + 1) :=
      pow_le_pow_left₀ (Nat.zero_le _) hbase (degree + 1)
    _ = _ := by rw [mul_pow, ← pow_mul]

/-- Paper: b:cons-few-words.
The explicit finite polynomial pattern bound is eventually strictly below
the actual complete word count. -/
theorem eventually_polynomialWordPatternBound_lt_words (modulus degree : ℕ)
    (hmodulus : 2 ≤ modulus) :
    ∀ᶠ length : ℕ in atTop,
      (2 * (length * (modulus * (degree + 1) * (length + 1) ^ degree + 2)) + 1) ^
        (degree + 1) < modulus ^ length := by
  filter_upwards [eventually_nat_shifted_monomial_lt_geometric
    ((2 * modulus * (degree + 1) + 5) ^ (degree + 1))
    ((degree + 1) * (degree + 1)) modulus hmodulus] with length hbound
  exact (polynomialWordPatternBound_le_monomial modulus degree length).trans_lt hbound

end GelfondSarnak.Targets
