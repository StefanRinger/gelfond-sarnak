module

public import GelfondSarnak.Stability.BlockCounting

@[expose] public section

/-! # The complete long-denominator branch of window stability -/

noncomputable section

namespace GelfondSarnak.Stability

open Classical Polynomial

/-- Paper: `a:grid-stability`, the enlarged rational-grid radius remains controlled by the
prescribed tolerance. -/
theorem stability_radius_bounds {Q B σ : ℝ} (hQ : 4 ≤ Q) (hB : 1 ≤ B)
    (hσ : 1 / Q ≤ σ) (hσone : σ ≤ 1) :
    let ρ := σ / Q + 1 / Q ^ 10 + 1 / (B * Q ^ 3)
    0 ≤ ρ ∧ ρ ≤ 1 ∧ Q * ρ ≤ 3 * σ := by
  have hQpos : 0 < Q := by linarith
  have hBpos : 0 < B := by linarith
  have hQone : 1 ≤ Q := by linarith
  have hσpos : 0 < σ := (one_div_pos.2 hQpos).trans_le hσ
  have hpow : Q ^ 2 ≤ Q ^ 10 := pow_le_pow_right₀ hQone (by decide)
  have hR : Q ^ 2 ≤ B * Q ^ 3 := by
    have h23 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQone (by decide)
    exact h23.trans (le_mul_of_one_le_left (by positivity) hB)
  have hε : 1 / Q ^ 10 ≤ 1 / Q ^ 2 := one_div_le_one_div_of_le (by positivity) hpow
  have hRinv : 1 / (B * Q ^ 3) ≤ 1 / Q ^ 2 := one_div_le_one_div_of_le (by positivity) hR
  have hQinv : 1 / Q ≤ 1 := (div_le_one hQpos).2 hQone
  have hQr : Q * (σ / Q + 1 / Q ^ 10 + 1 / (B * Q ^ 3)) ≤ 3 * σ := by
    calc
      _ ≤ Q * (σ / Q + 1 / Q ^ 2 + 1 / Q ^ 2) := by gcongr
      _ = σ + 2 * (1 / Q) := by field_simp; ring
      _ ≤ 3 * σ := by linarith
  dsimp
  refine ⟨by positivity, ?_, hQr⟩
  have hQrle : Q * (σ / Q + 1 / Q ^ 10 + 1 / (B * Q ^ 3)) ≤ 3 := by linarith
  nlinarith

/-- Paper: `a:grid-stability`, the long-denominator algebra with the last denominator block
included. -/
theorem large_denominator_algebra {Q B L K σ : ℝ} (hQ : 4 ≤ Q) (hB : 1 ≤ B)
    (hK : 0 < K) (hKR : K ≤ B * Q ^ 3) (hL : B * Q ^ 6 ≤ L)
    (hσ : 1 / Q ≤ σ) (hσone : σ ≤ 1) (hlarge : 1 / (2 * (σ / Q)) < K) :
    (L / K + 1) * (4 * Q + 1) *
      (2 * K * (σ / Q + 1 / Q ^ 10 + 1 / (B * Q ^ 3)) + 1) ≤ 80 * σ * L := by
  let ρ := σ / Q + 1 / Q ^ 10 + 1 / (B * Q ^ 3)
  have hQpos : 0 < Q := by linarith
  have hBpos : 0 < B := by linarith
  have hQone : 1 ≤ Q := by linarith
  have hσpos : 0 < σ := (one_div_pos.2 hQpos).trans_le hσ
  have hLpos : 0 < L := (mul_pos hBpos (pow_pos hQpos 6)).trans_le hL
  have hradius := stability_radius_bounds hQ hB hσ hσone
  change 0 ≤ ρ ∧ ρ ≤ 1 ∧ Q * ρ ≤ 3 * σ at hradius
  have hKL : K ≤ L := hKR.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hQone (by decide : 3 ≤ 6)) hBpos.le).trans hL)
  have hlarge' : Q / K ≤ 2 * σ := by
    have hΔ : 0 < 2 * (σ / Q) := by positivity
    have hh := (div_lt_iff₀ hΔ).1 hlarge
    have hQne := hQpos.ne'
    have heq : (K * (2 * (σ / Q))) * Q = 2 * σ * K := by field_simp
    have hm := mul_lt_mul_of_pos_right hh hQpos
    rw [one_mul, heq] at hm
    exact (div_le_iff₀ hK).2 (by nlinarith)
  have hQL : Q ≤ σ * L := by
    have hQ2L : Q ^ 2 ≤ L := by
      calc
        _ ≤ Q ^ 6 := pow_le_pow_right₀ hQone (by decide)
        _ ≤ B * Q ^ 6 := le_mul_of_one_le_left (by positivity) hB
        _ ≤ L := hL
    have hσQ : 1 ≤ σ * Q := (div_le_iff₀ hQpos).1 hσ
    have hh := mul_le_mul_of_nonneg_left hQ2L hσpos.le
    nlinarith
  calc
    _ ≤ (L / K + 1) * (5 * Q) * (2 * K * ρ + 1) := by
      change (L / K + 1) * (4 * Q + 1) * (2 * K * ρ + 1) ≤ _
      gcongr
      linarith
    _ = 10 * L * (Q * ρ) + 5 * L * (Q / K) + 10 * K * (Q * ρ) + 5 * Q := by
      field_simp
      ring
    _ ≤ 10 * L * (3 * σ) + 5 * L * (2 * σ) + 10 * L * (3 * σ) + 5 * (σ * L) := by
      have h₁ := mul_le_mul_of_nonneg_left hradius.2.2 (show 0 ≤ 10 * L by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hlarge' (show 0 ≤ 5 * L by positivity)
      have h₃ : 10 * K * (Q * ρ) ≤ 10 * L * (3 * σ) :=
        mul_le_mul (by nlinarith : 10 * K ≤ 10 * L) hradius.2.2
          (mul_nonneg hQpos.le hradius.1) (by positivity)
      have h₄ := mul_le_mul_of_nonneg_left hQL (by norm_num : (0 : ℝ) ≤ 5)
      exact add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
    _ ≤ 80 * σ * L := by nlinarith

/-- Paper: `a:grid-stability`, the full large-denominator branch with an explicit constant. -/
theorem large_denominator_stability {Q L B : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (c v : ℝ) (g : ℝ[X]) (α : ℚ)
    (hden : α.den ≤ B * Q ^ 3) (b : ℤ) (hb : |(b : ℝ)| ≤ B)
    {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hlarge : 1 / (2 * (σ / (Q : ℝ))) < α.den)
    (hreturn : circleNorm ((b : ℝ) * v) ≤ σ / Q)
    (happrox : |v - α| ≤ 1 / ((α.den : ℝ) * (B * Q ^ 3 : ℕ)))
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B), |g.eval y| ≤ 1 / (Q : ℝ) ^ 10) :
    ((polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ))).card : ℝ) ≤
      80 * σ * L := by
  have hQR : (4 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hQpos : 0 < Q := by omega
  have hR : 0 < B * Q ^ 3 := Nat.mul_pos hB (pow_pos hQpos _)
  have hσnonneg : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ 1 / Q).trans hσ
  have hradius := stability_radius_bounds hQR hBR hσ hσone
  have hcount := rational_block_change_count hQpos hR c v g α b
    (div_nonneg hσnonneg (Nat.cast_nonneg Q)) (by positivity : (0 : ℝ) ≤ 1 / (Q : ℝ) ^ 10)
    hb hreturn happrox hg (by simpa only [Nat.cast_mul, Nat.cast_pow] using hradius.2.1)
  have hLR : (B : ℝ) * (Q : ℝ) ^ 6 ≤ L := by
    exact_mod_cast (show B * Q ^ 6 ≤ L by simpa only [Nat.mul_comm] using hL)
  have halg := large_denominator_algebra (L := (L : ℝ)) hQR hBR
    (by exact_mod_cast α.den_pos) (by exact_mod_cast hden) hLR hσ hσone hlarge
  exact hcount.trans (by simpa only [Nat.cast_mul, Nat.cast_pow] using halg)

end GelfondSarnak.Stability
