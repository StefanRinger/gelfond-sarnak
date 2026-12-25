module

public import GelfondSarnak.Transfer.WeightParameters

@[expose] public section

/-! A single numerical scale comparison controls every occupied polynomial order. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer
noncomputable section

/-- The uniform numerical budget follows from the largest factorial and
three bounds at the largest power denominator. No mode or sum occurs in
these input inequalities. -/
theorem rowFourierBudget_of_uniform {r B L : ℕ} (hr : 1 ≤ r) (hB : 1 ≤ B)
    {H C F gap error : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C)
    (herror : 0 ≤ error) (herror_one : error ≤ 1)
    (hfrequency : (r.factorial : ℝ) * (B : ℝ) ^ r * (H * C) ≤ F)
    (hzero : (r : ℝ) / B ≤ error ^ (2 ^ r) / 3)
    (hendpoint : 6 * (2 : ℝ) ^ r * B / L ≤ error ^ (2 ^ r) / 3)
    (hlinear : 1 / (2 * L * gap) ≤ error ^ (2 ^ r) / 3) :
    RowFourierBudget r B L H C F gap error := by
  have hBreal : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hfactorial : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
  have hBpow : (1 : ℝ) ≤ (B : ℝ) ^ r := one_le_pow₀ hBreal
  have hHC := mul_nonneg hH hC
  refine ⟨herror, ?_, ?_, ?_⟩
  · apply le_trans _ hfrequency
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (1 : ℝ) ≤ (r.factorial : ℝ) * (B : ℝ) ^ r) hHC]
  · intro degree hdegree hdegree_r
    have hfac : (degree.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hdegree_r
    have hpow : (B : ℝ) ^ (degree - 1) ≤ (B : ℝ) ^ r :=
      pow_le_pow_right₀ hBreal (by omega)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hfac hpow (by positivity) (by positivity)) hHC).trans hfrequency
  · intro degree hdegree hdegree_r
    have hzero' : (degree - 1 : ℕ) / (B : ℝ) ≤ error ^ (2 ^ r) / 3 := by
      apply le_trans _ hzero
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : degree - 1 ≤ r)) (Nat.cast_nonneg _)
    have hp : (2 : ℝ) ^ (degree - 1) ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hendpoint' : vdError (degree - 1) B L ≤ error ^ (2 ^ r) / 3 := by
      apply le_trans _ hendpoint
      unfold vdError
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ^ (degree - 1) - 1 ≤ (2 : ℝ) ^ r)
        (Nat.cast_nonneg B)]
    have hpow : error ^ (2 ^ r) ≤ error ^ (2 ^ (degree - 1)) :=
      pow_le_pow_of_le_one herror herror_one (Nat.pow_le_pow_right (by omega) (by omega))
    exact (by linarith : (degree - 1 : ℕ) / (B : ℝ) + vdError (degree - 1) B L +
      1 / (2 * L * gap) ≤ error ^ (2 ^ r)).trans hpow

end
end GelfondSarnak.Transfer
