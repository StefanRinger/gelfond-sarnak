module

public import GelfondSarnak.Local.TreeFormalReturns

@[expose] public section

/-! # The exact grid-modulus and monomial losses in the fresh Taylor return -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Filter

/-- Paper: `b:sp-aff`, bounded formal variables contribute at most the original `gamma/100` power.
-/
theorem formal_input_power_bound {N gamma : ℝ} (hN : 1 ≤ N) (hgamma : 0 ≤ gamma)
    {s degree : ℕ} (hs : 1 ≤ s) (hdegree : degree ≤ s) :
    (N ^ (gamma / (100 * (s : ℝ)))) ^ degree ≤ N ^ (gamma / 100) := by
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hU : 1 ≤ N ^ (gamma / (100 * (s : ℝ))) := Real.one_le_rpow hN (by positivity)
  apply (pow_le_pow_right₀ hU hdegree).trans
  rw [rpow_nat_power (zero_le_one.trans hN)]
  apply Real.rpow_le_rpow_of_exponent_le hN
  have heq : gamma / (100 * (s : ℝ)) * s = gamma / 100 := by field_simp
  exact heq.le

/-- Paper: `b:sp-width`, passing from the largest child modulus to a divisor multiplies circle
distance only by the integer quotient. -/
theorem circleNorm_modulus_divisor {small large : ℕ} (hsmall : 0 < small) (hlarge : 0 < large) (hdiv : small ∣ large)
    (value : ℝ) :
    circleNorm (value / (small : ℝ)) ≤ (large / small : ℕ) * circleNorm (value / (large : ℝ)) := by
  have hratio : (large / small : ℕ) * small = large := Nat.div_mul_cancel hdiv
  have hsmallR : (small : ℝ) ≠ 0 := by exact_mod_cast hsmall.ne'
  have hlargeR : (large : ℝ) ≠ 0 := by exact_mod_cast hlarge.ne'
  have heq : value / (small : ℝ) = ((large / small : ℕ) : ℝ) * (value / (large : ℝ)) := by
    rw [Nat.cast_div hdiv hsmallR]
    field_simp
  rw [heq]
  exact circleNorm_nat_mul_le _ _

/-- Paper: `b:sp-aff`, the finite monomial and grid losses give exactly the exponent
`-89 gamma/100`. -/
theorem fresh_return_numeric {N gamma U b value : ℝ} (hN : 1 ≤ N) (hgamma : 0 ≤ gamma)
    (hb : 0 ≤ b) {degree ratio : ℕ} (hratio : (ratio : ℝ) ≤ N ^ (gamma / 10))
    (hU : U ^ degree ≤ N ^ (gamma / 100))
    (hvalue : circleNorm value ≤ b * U ^ degree * N ^ (-gamma)) :
    circleNorm ((ratio : ℝ) * value) ≤ b * N ^ (-(89 / 100 : ℝ) * gamma) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hval : circleNorm value ≤ b * N ^ (gamma / 100) * N ^ (-gamma) :=
    hvalue.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hb) (Real.rpow_nonneg hNpos.le _))
  have hh := (circleNorm_nat_mul_le ratio value).trans
    (mul_le_mul hratio hval (circleNorm_nonneg _) (Real.rpow_nonneg hNpos.le _))
  calc
    _ ≤ N ^ (gamma / 10) * (b * N ^ (gamma / 100) * N ^ (-gamma)) := hh
    _ = _ := by
      calc
        _ = b * (N ^ (gamma / 10) * N ^ (gamma / 100) * N ^ (-gamma)) := by ring
        _ = _ := by rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 2; ring

end GelfondSarnak.Local
