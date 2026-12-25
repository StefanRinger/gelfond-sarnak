module

public import GelfondSarnak.Local.LowerElimination

@[expose] public section

/-! # A weight-independent constant for every lower-elimination error -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The complete numerical error constant, depending only on finite counts and grid comparison. -/
def lowerErrorConstant (a r d : ℕ) (C : ℝ) : ℝ :=
  4 * (r : ℝ) * 2 ^ a * a + 6 + 13 * r * 2 ^ a +
    a * 2 ^ (a - 1) * 160 * (d + 1) * C + 6 * (2 ^ a - 1)

theorem lowerErrorConstant_nonneg (a r d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ lowerErrorConstant a r d C := by
  have hpow : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  unfold lowerErrorConstant
  positivity

/-- Paper: lower elimination in b:local-window.
The original interval endpoint loss is bounded by the smoothing scale. -/
theorem lower_interval_ratio {Q W L : ℕ} (hQ : 1 ≤ Q) (hW : 0 < W)
    (hL : Q ^ 6 * W ≤ L) {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) : (W : ℝ) / L ≤ σ := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  have hLpos : (0 : ℝ) < L := by
    exact_mod_cast (Nat.mul_pos (pow_pos (by omega : 0 < Q) 6) hW).trans_le hL
  have hp : (Q : ℝ) ≤ (Q : ℝ) ^ 6 := le_self_pow₀ (by exact_mod_cast hQ) (by decide)
  have hscale : (Q : ℝ) ^ 6 * W ≤ L := by exact_mod_cast hL
  apply le_trans _ hσ
  apply (div_le_div_iff₀ hLpos hQpos).2
  nlinarith

/-- Paper: lower elimination in b:local-window.
The exact error expression from the concrete elimination is at most
a structural constant times sigma, uniformly in all digit weights. -/
theorem lower_error_budget {a r Q W L d : ℕ} (hQ : 4 ≤ Q) (hW : 0 < W)
    (hL : Q ^ 6 * W ≤ L) (grid : Fin a → ℕ)
    (hgrid : ∀ j, 4 ≤ grid j ∧ grid j ≤ Q)
    {C σ : ℝ} (hC : 1 ≤ C) (hcompare : ∀ j, (Q : ℝ) ≤ C * grid j)
    (hσ : 1 / (Q : ℝ) ≤ σ) :
    4 * (r : ℝ) * 2 ^ a * a * σ +
      (2 + (r : ℝ) * 2 ^ a * Q) * (3 / (Q : ℝ) ^ 15) +
      (2 : ℝ) ^ a * r * (2 * Q * (2 * (1 / (Q : ℝ) ^ 10) + 3 / (Q : ℝ) ^ 15)) +
      (∑ j, (2 : ℝ) ^ (a - 1) * (160 * ((d : ℝ) + 1) * lowerGridTolerance Q (grid j) σ)) +
        vdError a W L ≤ lowerErrorConstant a r d C * σ := by
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hQpos : (0 : ℝ) < Q := lt_of_lt_of_le zero_lt_one hQone
  have hσnonneg : 0 ≤ σ := (by positivity : 0 ≤ 1 / (Q : ℝ)).trans hσ
  have h10 : 1 / (Q : ℝ) ^ 10 ≤ 1 / (Q : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hQone (by decide))
  have h15 : 1 / (Q : ℝ) ^ 15 ≤ 1 / (Q : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hQone (by decide))
  have hres : 2 * (Q : ℝ) * (2 * (1 / (Q : ℝ) ^ 10) + 3 / (Q : ℝ) ^ 15) ≤ 10 * σ := by
    calc
      _ ≤ 2 * (Q : ℝ) * (2 * (1 / (Q : ℝ) ^ 2) + 3 * (1 / (Q : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := mul_le_mul_of_nonneg_left h15 (by norm_num : (0 : ℝ) ≤ 3)
        rw [mul_one_div] at h
        nlinarith
      _ = 10 * (1 / (Q : ℝ)) := by field_simp; ring
      _ ≤ 10 * σ := by linarith
  have hhaar : (2 + (r : ℝ) * 2 ^ a * Q) * (3 / (Q : ℝ) ^ 15) ≤
      (6 + 3 * (r : ℝ) * 2 ^ a) * σ := by
    calc
      _ ≤ ((2 + (r : ℝ) * 2 ^ a) * Q) * (3 * (1 / (Q : ℝ) ^ 2)) := by
        apply mul_le_mul
        · nlinarith
        · have h := mul_le_mul_of_nonneg_left h15 (by norm_num : (0 : ℝ) ≤ 3)
          simpa only [mul_one_div] using h
        · positivity
        · positivity
      _ = (6 + 3 * (r : ℝ) * 2 ^ a) * (1 / (Q : ℝ)) := by field_simp; ring
      _ ≤ (6 + 3 * (r : ℝ) * 2 ^ a) * σ := mul_le_mul_of_nonneg_left hσ (by positivity)
  have hpair : (∑ j, (2 : ℝ) ^ (a - 1) * (160 * ((d : ℝ) + 1) * lowerGridTolerance Q (grid j) σ)) ≤
      (a : ℝ) * 2 ^ (a - 1) * 160 * (d + 1) * C * σ := by
    calc
      _ ≤ ∑ _j : Fin a, (2 : ℝ) ^ (a - 1) * (160 * ((d : ℝ) + 1) * (C * σ)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (lowerGridTolerance_le (lt_of_lt_of_le (by decide : 0 < 4) (hgrid j).1) (hgrid j).2 hσ hC (hcompare j))
            (by positivity)) (by positivity)
      _ = _ := by simp; ring
  have hratio := lower_interval_ratio (by omega : 1 ≤ Q) hW hL hσ
  have hpow : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have hvd : vdError a W L ≤ 6 * ((2 : ℝ) ^ a - 1) * σ := by
    have h := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 6 * ((2 : ℝ) ^ a - 1))
    simpa only [vdError, mul_div_assoc] using h
  have hres' := mul_le_mul_of_nonneg_left hres (by positivity : 0 ≤ (2 : ℝ) ^ a * r)
  unfold lowerErrorConstant
  nlinarith

end GelfondSarnak.Local
