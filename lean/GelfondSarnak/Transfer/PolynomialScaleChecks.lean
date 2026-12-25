module

public import GelfondSarnak.Transfer.PolynomialCappedFixed

@[expose] public section

/-! # The original product scale supplies the local polynomial scale checks -/

set_option autoImplicit false

namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters TestGeometry

/-- Paper: b:sp-bil, b:mb-scalechecks. Every Type-I inner range is at least the square root of the
original product scale. -/
theorem typeI_inner_scale_lower {X m b : ℝ} (hX : 1 ≤ X) (hm : 1 ≤ m)
    (hb : b ≤ 1 / 4) (hmupper : m ≤ X ^ (2 * b)) : X ^ (1 / 2 : ℝ) ≤ X / m := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hmpos : 0 < m := zero_lt_one.trans_le hm
  have hmpow : m ≤ X ^ (1 / 2 : ℝ) :=
    hmupper.trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
  apply (le_div_iff₀ hmpos).mpr
  calc
    _ ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hmpow (Real.rpow_nonneg hXpos.le _)
    _ = X := by rw [← Real.rpow_add hXpos]; norm_num

/-- Paper: b:mb-scalechecks. The stated small Type-I splitting exponent gives the actual coefficient
bound at N=(X/m)^zeta, uniformly in every original multiplier. -/
theorem eventually_typeI_polynomial_scalecheck {s : ℕ} (hs : 1 ≤ s)
    {A alpha b zeta : ℝ} (hA : 0 < A) (halpha : 0 < alpha) (hzeta : 0 < zeta)
    (hb : b ≤ 1 / 4) (hsmall : b ≤ alpha * zeta / (10 ^ 6 * (s : ℝ))) :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℝ, 1 ≤ m → m ≤ X ^ (2 * b) →
      A ≤ A * m ^ s ∧ A * m ^ s ≤ ((X / m) ^ zeta) ^ (alpha / 1000) := by
  have hsreal : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hsmall' := (le_div_iff₀ (by positivity : 0 < 10 ^ 6 * (s : ℝ))).mp hsmall
  have hexp : alpha * zeta / 4000 + 2 * b * (s : ℝ) ≤ alpha * zeta / 2000 := by
    nlinarith [mul_pos halpha hzeta]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_constant_le_rpow (by positivity : 0 < alpha * zeta / 4000) A] with X hX hAscale
  intro m hm hmupper
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hmpos : 0 < m := zero_lt_one.trans_le hm
  have hY := typeI_inner_scale_lower hX hm hb hmupper
  have hNlower : X ^ (zeta / 2) ≤ (X / m) ^ zeta := by
    calc
      _ = (X ^ (1 / 2 : ℝ)) ^ zeta := by rw [← Real.rpow_mul hXpos.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hY hzeta.le
  have htarget : X ^ (alpha * zeta / 2000) ≤ ((X / m) ^ zeta) ^ (alpha / 1000) := by
    calc
      _ = (X ^ (zeta / 2)) ^ (alpha / 1000) := by rw [← Real.rpow_mul hXpos.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hNlower (by positivity)
  refine ⟨?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hm : (1 : ℝ) ≤ m ^ s) hA.le
    simpa only [mul_one] using hh
  · calc
      A * m ^ s ≤ X ^ (alpha * zeta / 4000) * (X ^ (2 * b)) ^ s :=
        mul_le_mul hAscale (pow_le_pow_left₀ hmpos.le hmupper _) (pow_nonneg hmpos.le _) (Real.rpow_nonneg hXpos.le _)
      _ = X ^ (alpha * zeta / 4000 + 2 * b * (s : ℝ)) := by
        rw [rpow_nat_power hXpos.le, ← Real.rpow_add hXpos]
      _ ≤ X ^ (alpha * zeta / 2000) := Real.rpow_le_rpow_of_exponent_le hX hexp
      _ ≤ _ := htarget

/-- Paper: b:mb-scalechecks. The actual Type-II multiplier range dominates N^(5000*C1), with the
original factor four retained. -/
theorem eventually_typeII_polynomial_scalecheck {b zeta C : ℝ}
    (hb : 0 < b) (hzeta : 0 < zeta) (hC : 0 < C)
    (hsmall : zeta ≤ b / (20000 * C)) :
    ∀ᶠ X : ℝ in atTop, ∀ M Y : ℝ,
      X ^ b / 4 ≤ M → 0 ≤ Y → Y ≤ 4 * X → (Y ^ zeta) ^ (5000 * C) ≤ M := by
  have hsmall' := (le_div_iff₀ (by positivity : 0 < 20000 * C)).mp hsmall
  have hexp : 2 * (zeta * (5000 * C)) ≤ b / 2 := by nlinarith
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_rpow_le_const_mul_rpow (by norm_num : (0 : ℝ) < 1 / 4)
      (by linarith : b / 2 < b)] with X hX hmargin
  intro M Y hM hY hYupper
  have hXpos : 0 < X := by linarith
  have hYsquare : Y ≤ X ^ (2 : ℝ) := by norm_num; nlinarith
  calc
    (Y ^ zeta) ^ (5000 * C) = Y ^ (zeta * (5000 * C)) := (Real.rpow_mul hY _ _).symm
    _ ≤ (X ^ (2 : ℝ)) ^ (zeta * (5000 * C)) :=
      Real.rpow_le_rpow hY hYsquare (by positivity)
    _ = X ^ (2 * (zeta * (5000 * C))) := (Real.rpow_mul hXpos.le _ _).symm
    _ ≤ X ^ (b / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    _ ≤ X ^ b / 4 := by simpa only [div_eq_mul_inv, mul_comm, one_mul] using hmargin
    _ ≤ M := hM

end
end GelfondSarnak.Transfer
