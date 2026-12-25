module

public import GelfondSarnak.Transfer.PolynomialInputBounds

@[expose] public section

/-! # Exact rounded top moduli dominate the original polynomial input bounds -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
noncomputable section

namespace GelfondSarnak.Transfer

open Classical Polynomial Parameters Targets Filter

/-- Paper: b:sp-pol, b:glob-coefficient-uniformity. The exact ceiling top modulus is at least the
prescribed real power. -/
theorem rpow_le_rounded_top_modulus {Q : ℕ} (hQ : 2 ≤ Q) {N : ℝ} (hN : 0 < N)
    (length : ℝ) :
    N ^ length ≤ (Q : ℝ) ^ roundedHeight Q N length := by
  have hQone : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < Q := zero_lt_one.trans hQone
  calc
    N ^ length = (Q : ℝ) ^ (length * Real.logb (Q : ℝ) N) := by
      rw [mul_comm length, Real.rpow_mul hQpos.le,
        Real.rpow_logb hQpos hQone.ne' hN]
    _ ≤ (Q : ℝ) ^ (roundedHeight Q N length : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQone.le (Nat.le_ceil _)
    _ = _ := Real.rpow_natCast _ _

/-- Paper: b:sp-pol, b:glob-coefficient-uniformity. The actual original upper height has the same
exact lower modulus bound. -/
theorem local_top_modulus_ge {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) {N : ℝ} (hN : 0 < N) (a : Fin shape.baseCount)
    (hQ : 2 ≤ localBaseRadix fixed epsilon N a) :
    N ^ fixed.windowLength ≤
      (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
  rw [localUpperHeight_eq_rounded]
  exact rpow_le_rounded_top_modulus hQ hN fixed.windowLength

/-- Paper: b:sp-pol. An absolute original input bound gives the strict integer floor truncation
required by the original window identity. -/
theorem floor_lt_local_top_modulus {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon : ℝ) {N value : ℝ} (hN : 0 < N) (a : Fin shape.baseCount)
    (hQ : 2 ≤ localBaseRadix fixed epsilon N a)
    (hvalue : |value| < N ^ fixed.windowLength) :
    Int.floor value <
      (localBaseRadix fixed epsilon N a : ℤ) ^ localUpperHeight fixed epsilon N a := by
  apply Int.floor_lt.mpr
  norm_cast
  simpa only [Nat.cast_pow] using
    ((le_abs_self value).trans_lt hvalue).trans_le (local_top_modulus_ge fixed epsilon hN a hQ)

/-- Paper: b:sp-pol. Every fixed polynomial has a common power-box threshold with an arbitrary
strict exponent margin. -/
theorem eventually_fixed_polynomial_power_growth (P : ℝ[X]) (kappa exponent : ℝ)
    (hkappa : 0 ≤ kappa) (hmargin : kappa * P.natDegree < exponent) :
    ∀ᶠ Y : ℝ in atTop, ∀ x : ℝ, |x| ≤ 6 * Y ^ kappa → |P.eval x| < Y ^ exponent := by
  let C := ((P.natDegree : ℝ) + 1) * 6 ^ P.natDegree * fixedPolynomialCoefficientBound P
  let middle := (kappa * P.natDegree + exponent) / 2
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_const_mul_rpow_le C (show kappa * P.natDegree < middle by dsimp [middle]; linarith)]
    with Y hY hbudget
  intro x hx
  have hbound := fixed_polynomial_input_growth P (Real.one_le_rpow hY.le hkappa) hx
  rw [rpow_nat_power (zero_le_one.trans hY.le)] at hbound
  exact hbound.trans_lt (hbudget.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt hY (show middle < exponent by dsimp [middle]; linarith)))

/-- Paper: b:sp-pol. Fixed original multiplier/position inputs lie below every original ceiling top
modulus at one threshold. -/
theorem eventually_fixed_original_polynomial_truncation {shape : LocalShape}
    (fixed : LocalFixed shape) (P : ℝ[X]) (kappa zeta : ℝ)
    (hkappa : 0 ≤ kappa) (hzeta : 0 < zeta)
    (hmargin : kappa * P.natDegree < zeta * fixed.windowLength) :
    ∀ᶠ Y : ℝ in atTop, ∀ X m center position shift : ℝ,
      Y ≤ center → center ≤ 2 * Y → 1 ≤ m → m * Y ≤ 2 * X →
      0 ≤ position → position ≤ X → |shift| ≤ Y / 2 → X ≤ Y ^ kappa →
      ∀ a : Fin shape.baseCount,
        2 ≤ localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a →
        Int.floor (P.eval (m * (center + shift) + position)) <
          (localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a : ℤ) ^
            localUpperHeight fixed (localEpsilon fixed) (Y ^ zeta) a := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_fixed_polynomial_power_growth P kappa (zeta * fixed.windowLength) hkappa hmargin]
    with Y hY hgrowth
  intro X m center position shift hn hn' hm hmY hj hj' hshift hXY a hQ
  apply floor_lt_local_top_modulus fixed (localEpsilon fixed) (Real.rpow_pos_of_pos hY _) a hQ
  rw [← Real.rpow_mul hY.le]
  apply hgrowth
  exact (actual_polynomial_argument_bounds hY ⟨hn, hn'⟩ hm hmY ⟨hj, hj'⟩ hshift).2.trans
    (mul_le_mul_of_nonneg_left hXY (by norm_num))

/-- Paper: b:glob-coefficient-uniformity. The top-modulus bound remains uniform for all
coefficient-capped input polynomials; no sign assertion is made. -/
theorem eventually_uniform_original_polynomial_truncation {shape : LocalShape}
    (fixed : LocalFixed shape) (degree : ℕ) (B kappa zeta : ℝ)
    (hkappa : 0 ≤ kappa) (hzeta : 0 < zeta)
    (hmargin : B + kappa * degree < zeta * fixed.windowLength) :
    ∀ᶠ Y : ℝ in atTop, ∀ P : ℝ[X], P.natDegree ≤ degree →
      (∀ i ≤ degree, |P.coeff i| ≤ Y ^ B) →
      ∀ X m center position shift : ℝ,
      Y ≤ center → center ≤ 2 * Y → 1 ≤ m → m * Y ≤ 2 * X →
      0 ≤ position → position ≤ X → |shift| ≤ Y / 2 → X ≤ Y ^ kappa →
      ∀ a : Fin shape.baseCount,
        2 ≤ localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a →
        Int.floor (P.eval (m * (center + shift) + position)) <
          (localBaseRadix fixed (localEpsilon fixed) (Y ^ zeta) a : ℤ) ^
            localUpperHeight fixed (localEpsilon fixed) (Y ^ zeta) a := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_uniform_polynomial_input_growth degree B kappa (zeta * fixed.windowLength) hkappa hmargin]
    with Y hY hgrowth
  intro P hP hcoeff X m center position shift hn hn' hm hmY hj hj' hshift hXY a hQ
  apply floor_lt_local_top_modulus fixed (localEpsilon fixed) (Real.rpow_pos_of_pos hY _) a hQ
  rw [← Real.rpow_mul hY.le]
  apply hgrowth P hP hcoeff
  exact (actual_polynomial_argument_bounds hY ⟨hn, hn'⟩ hm hmY ⟨hj, hj'⟩ hshift).2.trans
    (mul_le_mul_of_nonneg_left hXY (by norm_num))

/-- Paper: b:glob-coefficient-uniformity. Original coefficient bounds at the global scale transfer
to the true interval scale. -/
theorem original_coefficient_scale {degree : ℕ} {X Y kappa B : ℝ}
    (hX : 0 ≤ X) (hY : 0 < Y) (hB : 0 ≤ B) (hXY : X ≤ Y ^ kappa)
    (P : ℝ[X]) (hcoeff : ∀ i ≤ degree, |P.coeff i| ≤ X ^ B) :
    ∀ i ≤ degree, |P.coeff i| ≤ Y ^ (kappa * B) := by
  intro i hi
  apply (hcoeff i hi).trans
  calc
    X ^ B ≤ (Y ^ kappa) ^ B := Real.rpow_le_rpow hX hXY hB
    _ = Y ^ (kappa * B) := (Real.rpow_mul hY.le _ _).symm

end GelfondSarnak.Transfer
