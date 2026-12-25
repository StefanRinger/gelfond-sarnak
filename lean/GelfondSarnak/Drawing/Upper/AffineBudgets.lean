module

public import GelfondSarnak.Drawing.Upper.AffineFourier
public import GelfondSarnak.Parameters.Exponents

@[expose] public section

/-! # Exact affine-root truncation, normalization, and discrepancy budgets -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

/-- Paper: b:sp-inherit. The original affine leaf length controls the geometric sum after
multiplying by the root-test gap. -/
theorem affine_upper_length_gap {Q B : ℕ} (hQ : 1 ≤ Q)
    (hB : (Q : ℝ) ^ 200 ≤ (B : ℝ)) :
    (Q : ℝ) ^ 100 ≤ (B : ℝ) * (Q : ℝ) ^ (-(100 : ℝ)) := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  calc
    (Q : ℝ) ^ 100 = (Q : ℝ) ^ 200 * (Q : ℝ) ^ (-(100 : ℝ)) := by
      rw [← Real.rpow_natCast (Q : ℝ) 200, ← Real.rpow_add hQpos]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hQpos.le _)

/-- Paper: b:sp-inherit. Cutting off the actual tent at `Q^30` and dividing by its mean `Q^-2`
leaves a uniform `3/Q^26` Fourier bound. -/
theorem affine_upper_fourier_budget {Q B : ℕ} (hQ : 1 ≤ Q)
    (hB : (Q : ℝ) ^ 200 ≤ (B : ℝ)) :
    (((Q : ℝ) ^ 2)⁻¹)⁻¹ *
      (1 / (2 * (B : ℝ) * (Q : ℝ) ^ (-(100 : ℝ))) +
        2 / (((Q : ℝ) ^ 2)⁻¹ * (Q : ℝ) ^ 30)) ≤ 3 / (Q : ℝ) ^ 26 := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQone : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hgap := affine_upper_length_gap hQ hB
  have hprodpos : 0 < (B : ℝ) * (Q : ℝ) ^ (-(100 : ℝ)) := (pow_pos hQpos 100).trans_le hgap
  have hgeo : 1 / (2 * (B : ℝ) * (Q : ℝ) ^ (-(100 : ℝ))) ≤ 1 / (Q : ℝ) ^ 100 := by
    apply one_div_le_one_div_of_le (pow_pos hQpos 100)
    nlinarith
  rw [inv_inv]
  calc
    _ ≤ (Q : ℝ) ^ 2 * (1 / (Q : ℝ) ^ 100 + 2 / (((Q : ℝ) ^ 2)⁻¹ * (Q : ℝ) ^ 30)) :=
      mul_le_mul_of_nonneg_left (add_le_add hgeo le_rfl) (by positivity)
    _ = 1 / (Q : ℝ) ^ 98 + 2 / (Q : ℝ) ^ 26 := by
      field_simp
    _ ≤ 1 / (Q : ℝ) ^ 26 + 2 / (Q : ℝ) ^ 26 := by
      apply add_le_add _ le_rfl
      exact one_div_le_one_div_of_le (pow_pos hQpos 26)
        (pow_le_pow_right₀ hQone (by decide : 26 ≤ 98))
    _ = 3 / (Q : ℝ) ^ 26 := by ring

/-- Paper: b:sp-inherit. The low Fejer cutoff `Q^8` turns the proved affine Fourier bound into
`5/Q^4` arc discrepancy. -/
theorem affine_upper_arc_budget {Q : ℕ} (hQ : 1 ≤ Q) :
    2 / Real.sqrt ((Q ^ 8 : ℕ) : ℝ) + ((Q ^ 8 : ℕ) : ℝ) * (3 / (Q : ℝ) ^ 26) ≤
      5 * (Q : ℝ) ^ (-(4 : ℝ)) := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQone : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hsqrt : Real.sqrt ((Q ^ 8 : ℕ) : ℝ) = (Q : ℝ) ^ 4 := by
    rw [Nat.cast_pow, show (Q : ℝ) ^ 8 = ((Q : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt, Nat.cast_pow, Real.rpow_neg hQpos.le]
  simp only [Real.rpow_ofNat]
  have heq : (Q : ℝ) ^ 8 * (3 / (Q : ℝ) ^ 26) = 3 / (Q : ℝ) ^ 18 := by
    field_simp
  rw [heq]
  have hpow : 3 / (Q : ℝ) ^ 18 ≤ 3 / (Q : ℝ) ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hQpos 4)
      (pow_le_pow_right₀ hQone (by decide : 4 ≤ 18))
  calc
    _ ≤ 2 / (Q : ℝ) ^ 4 + 3 / (Q : ℝ) ^ 4 := add_le_add le_rfl hpow
    _ = _ := by field_simp <;> ring

/-- Paper: b:window-tree. Every affine leaf difference exponent is far above the absolute
geometric-sum requirement. -/
theorem affine_leaf_length_exponent (K e : ℕ) :
    200 ≤ 2 * Parameters.leafDifferenceExponent 1 K e := by
  unfold Parameters.leafDifferenceExponent Parameters.leafMultiplier
  norm_num
  have hprod := Nat.mul_le_mul (show 1 ≤ K + 1 + 5 by omega)
    (show 10 ≤ Parameters.leafExponent 1 K (e + 1) + 10 by omega)
  nlinarith

end GelfondSarnak.Drawing
