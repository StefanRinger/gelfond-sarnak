import GelfondSarnak.PisotNumeration.COstCDirArith

/-!
# Numerical bounds for c:ostrowski-directions

For `Q ≥ 100(A+1)`, `Q^{-1/10} ≤ σ ≤ 1`, `Δ = σ/Q`: `Q^{-2} ≤ Δ ≤ 1/Q`, and the discrepancy
errors `22 Q^{-300}`, `52 Q^{-300}` (even after multiplication by `q_h ≤ (A+1) Q^{99}`) and
`118 Q^{-15}` are at most `Δ³/100` ("since `q_h ≪ Q^{100}`", "the total discrepancy cost is
`O(Q^{122} Q^{-300})`").
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

noncomputable section

/-- `C Q^{-e₂} ≤ Q^{-e₁}` if `C ≤ Q²` and `e₁ + 2 ≤ e₂`. -/
theorem costc_rpow_absorb {Q C e₁ e₂ : ℝ} (n : ℕ) (hQ : 1 ≤ Q) (hC : C ≤ Q ^ n)
    (he : e₁ + n ≤ e₂) : C * Q ^ (-e₂) ≤ Q ^ (-e₁) := by
  have hQ0 : 0 < Q := by linarith
  calc C * Q ^ (-e₂) ≤ Q ^ n * Q ^ (-e₂) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = Q ^ ((n : ℝ) - e₂) := by
        rw [← Real.rpow_natCast Q n, ← Real.rpow_add hQ0]; ring_nf
    _ ≤ Q ^ (-e₁) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

/-- The numerical bounds used in c:ostrowski-directions. -/
theorem costc_dir_num {A : ℕ} {Q σ : ℝ} (hQ : 100 * ((A : ℝ) + 1) ≤ Q)
    (hσ1 : Q ^ (-(1 / 10) : ℝ) ≤ σ) (hσ2 : σ ≤ 1) :
    0 < σ / Q ∧ σ / Q ≤ 1 / Q ∧ σ / Q ≤ 1 / 100 ∧ 1 / Q ^ 2 ≤ σ / Q ∧
      100 * (22 * Q ^ (-300 : ℝ) * (((A : ℝ) + 1) * Q ^ (99 : ℝ))) ≤ (σ / Q) ^ 3 ∧
      100 * (52 * Q ^ (-300 : ℝ) * (((A : ℝ) + 1) * Q ^ (99 : ℝ))) ≤ (σ / Q) ^ 3 ∧
      100 * (118 * Q ^ (-(30 / 2) : ℝ)) ≤ (σ / Q) ^ 3 := by
  have hA : (1 : ℝ) ≤ (A : ℝ) + 1 := by linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)]
  have hQ1 : 100 ≤ Q := by nlinarith
  have hQ0 : 0 < Q := by linarith
  have hQone : 1 ≤ Q := by linarith
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ1
  -- `Δ ≥ Q^{-11/10}`
  have hΔlow : Q ^ (-(11 / 10) : ℝ) ≤ σ / Q := by
    rw [le_div_iff₀ hQ0]
    calc Q ^ (-(11 / 10) : ℝ) * Q = Q ^ (-(1 / 10) : ℝ) := by
          rw [show (-(1 / 10) : ℝ) = -(11 / 10) + 1 by norm_num, Real.rpow_add hQ0, Real.rpow_one]
      _ ≤ σ := hσ1
  have hΔ3 : Q ^ (-(33 / 10) : ℝ) ≤ (σ / Q) ^ 3 := by
    calc Q ^ (-(33 / 10) : ℝ) = (Q ^ (-(11 / 10) : ℝ)) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; norm_num
      _ ≤ (σ / Q) ^ 3 := pow_le_pow_left₀ (by positivity) hΔlow 3
  have hQ2 : (100 * ((A : ℝ) + 1)) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) hQ 2
  have hcomb : ∀ c : ℝ, 0 ≤ c → c ≤ 100 →
      100 * (c * Q ^ (-300 : ℝ) * (((A : ℝ) + 1) * Q ^ (99 : ℝ))) ≤ (σ / Q) ^ 3 := by
    intro c hc0 hc1
    have e : 100 * (c * Q ^ (-300 : ℝ) * (((A : ℝ) + 1) * Q ^ (99 : ℝ))) =
        (100 * c * ((A : ℝ) + 1)) * Q ^ (-(201 : ℝ)) := by
      rw [show (-(201 : ℝ)) = -300 + 99 by norm_num, Real.rpow_add hQ0]; ring
    rw [e]
    refine le_trans (costc_rpow_absorb 2 hQone ?_ (by norm_num : (33 / 10 : ℝ) + 2 ≤ 201)) hΔ3
    have : 100 * c * ((A : ℝ) + 1) ≤ (100 * ((A : ℝ) + 1)) ^ 2 := by nlinarith
    linarith
  refine ⟨by positivity, ?_, ?_, ?_, hcomb 22 (by norm_num) (by norm_num),
    hcomb 52 (by norm_num) (by norm_num), ?_⟩
  · exact div_le_div_of_nonneg_right hσ2 hQ0.le
  · calc σ / Q ≤ 1 / Q := div_le_div_of_nonneg_right hσ2 hQ0.le
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hQ1
  · refine le_trans ?_ hΔlow
    rw [Real.rpow_neg hQ0.le, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc Q ^ (11 / 10 : ℝ) ≤ Q ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQone (by norm_num)
      _ = Q ^ 2 := Real.rpow_natCast Q 2
  · refine le_trans ?_ hΔ3
    have e : 100 * (118 * Q ^ (-(30 / 2) : ℝ)) = 11800 * Q ^ (-(15 : ℝ)) := by norm_num; ring
    rw [e]
    refine costc_rpow_absorb 3 hQone ?_ (by norm_num)
    have h100 : (100 : ℝ) ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ (by norm_num) hQ1 3
    norm_num at h100 ⊢
    linarith

end

end GelfondSarnak.PisotNumeration.COst
