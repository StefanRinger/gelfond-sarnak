module

public import GelfondSarnak.Drawing.FiniteLawMeasure

@[expose] public section

/-! Quantitative power budgets for the lower-window drawing law. -/
set_option autoImplicit false
namespace GelfondSarnak.Drawing
noncomputable section

/-- The lower radius is exactly half the required slope-difference tolerance. -/
def lowerDrawRadius (Q : ℕ) (σ : ℝ) : ℝ := σ / (2 * (Q : ℝ))

/-- The scale lower bound gives enough sampling length after multiplication by the nonresonance gap.
-/
theorem lowerDraw_length_gap {Q W : ℕ} (hQ : 1 ≤ Q) (A : ℝ)
    (hW : (Q : ℝ) ^ (A + 50) ≤ (W : ℝ)) :
    (Q : ℝ) ^ 50 ≤ (W : ℝ) * (Q : ℝ) ^ (-A) := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  calc
    (Q : ℝ) ^ 50 = (Q : ℝ) ^ (A + 50) * (Q : ℝ) ^ (-A) := by
      rw [← Real.rpow_add hQpos]
      norm_num [show A + 50 + -A = (50 : ℝ) by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg hQpos.le _)

/-- The radius conditions in the paper imply the simple cubic budget needed
for the mixed Fourier tail. -/
theorem lowerDraw_cubic_budget {Q : ℕ} {σ : ℝ} (hQ : 1 ≤ Q)
    (hσ : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ σ) : 1 ≤ (Q : ℝ) * σ ^ 3 := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQone : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hσnonnegative : 0 ≤ σ := (Real.rpow_nonneg hQpos.le _).trans hσ
  have hpow : (Q : ℝ) ^ (-3 / 10 : ℝ) ≤ σ ^ 3 := by
    calc
      (Q : ℝ) ^ (-3 / 10 : ℝ) = ((Q : ℝ) ^ (-1 / 10 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
        congr 1
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hQpos.le _) hσ 3
  calc
    (1 : ℝ) ≤ (Q : ℝ) ^ (7 / 10 : ℝ) := Real.one_le_rpow hQone (by norm_num)
    _ = (Q : ℝ) * (Q : ℝ) ^ (-3 / 10 : ℝ) := by
      rw [show (7 / 10 : ℝ) = 1 + (-3 / 10 : ℝ) by norm_num,
        Real.rpow_add hQpos, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hQpos.le

/-- The same assumptions imply all simpler linear radius budgets. -/
theorem lowerDraw_linear_budget {Q : ℕ} {σ : ℝ} (hQ : 1 ≤ Q)
    (hσ : (Q : ℝ) ^ (-1 / 10 : ℝ) ≤ σ) (hσone : σ ≤ 1) : 1 ≤ (Q : ℝ) * σ := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hσnonnegative : 0 ≤ σ := (Real.rpow_nonneg hQpos.le _).trans hσ
  have hcube := lowerDraw_cubic_budget hQ hσ
  have hσsq : σ ^ 2 ≤ 1 := by nlinarith
  have hσcube : σ ^ 3 ≤ σ := by nlinarith
  exact hcube.trans (mul_le_mul_of_nonneg_left hσcube hQpos.le)

/-- The exact high-frequency Fejer budget is uniformly at most `3/Q^15`. -/
theorem lowerDraw_unweighted_error {Q W : ℕ} (hQ : 1 ≤ Q) {A : ℝ}
    (hW : (Q : ℝ) ^ (A + 50) ≤ (W : ℝ)) :
    2 / Real.sqrt (((Q ^ 30 : ℕ) : ℝ)) +
      (((Q ^ 30 : ℕ) : ℝ)) / (2 * (W : ℝ) * (Q : ℝ) ^ (-A)) ≤
        3 / (Q : ℝ) ^ 15 := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQone : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hgap := lowerDraw_length_gap hQ A hW
  have hgapPositive : 0 < (W : ℝ) * (Q : ℝ) ^ (-A) := (by positivity : 0 < (Q : ℝ) ^ 50).trans_le hgap
  have hsqrt : Real.sqrt (((Q ^ 30 : ℕ) : ℝ)) = (Q : ℝ) ^ 15 := by
    rw [Nat.cast_pow, show (Q : ℝ) ^ 30 = ((Q : ℝ) ^ 15) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt, Nat.cast_pow]
  have hmode : (Q : ℝ) ^ 30 / (2 * (W : ℝ) * (Q : ℝ) ^ (-A)) ≤
      1 / (Q : ℝ) ^ 15 := by
    apply (div_le_div_iff₀ (by nlinarith : 0 < 2 * (W : ℝ) * (Q : ℝ) ^ (-A)) (by positivity)).mpr
    have hpower : (Q : ℝ) ^ 45 ≤ (Q : ℝ) ^ 50 := pow_le_pow_right₀ hQone (by decide)
    have heq : (Q : ℝ) ^ 30 * (Q : ℝ) ^ 15 = (Q : ℝ) ^ 45 := by ring
    rw [heq]
    nlinarith
  calc
    _ ≤ 2 / (Q : ℝ) ^ 15 + 1 / (Q : ℝ) ^ 15 := add_le_add le_rfl hmode
    _ = _ := by ring

end
end GelfondSarnak.Drawing
