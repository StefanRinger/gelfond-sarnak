module

public import GelfondSarnak.Inverse.LinearCore

@[expose] public section

/-! # The complete linear inverse estimate with the exponent ten -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

/-- Paper: a:weyl-inverse. The numerical exponent-ten budget supplies all linear counting margins.
-/
theorem linear_inverse_numerics (T Y eta : ℝ) (hT : 8 ≤ T) (hY : T ^ 10 ≤ Y)
    (heta : 0 ≤ eta) (hetaUpper : eta ≤ (T ^ 10)⁻¹) :
    0 < T ∧ 0 < Y ∧ 2 < Y / T ∧
      3 / Y + 4 * eta + 16 * T * eta ≤ 1 / (2 * T) ∧
      4 * T * eta ≤ 1 ∧ 4 * T ≤ T ^ 10 ∧
      48 * T ^ 2 ≤ T ^ 10 ∧ 4 * T + 96 * T ^ 2 ≤ T ^ 10 := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hY0 : 0 < Y := (pow_pos hT0 10).trans_le hY
  have h8 : (128 : ℝ) ≤ T ^ 8 := by
    have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hT 3
    have h38 : T ^ 3 ≤ T ^ 8 := pow_le_pow_right₀ hT1 (by norm_num)
    norm_num at h3
    linarith
  have hbig : 128 * T ^ 2 ≤ T ^ 10 := by
    have hh := mul_le_mul_of_nonneg_right h8 (sq_nonneg T)
    simpa only [← pow_add, show 8 + 2 = 10 by decide] using hh
  have hTT : T ≤ T ^ 2 := by nlinarith
  have h4 : 4 * T ≤ T ^ 10 := by nlinarith
  have h48 : 48 * T ^ 2 ≤ T ^ 10 := by nlinarith
  have h96 : 4 * T + 96 * T ^ 2 ≤ T ^ 10 := by nlinarith
  have hlarge : 2 < Y / T := (lt_div_iff₀ hT0).2 (by nlinarith)
  have hinv : 1 / Y ≤ (T ^ 10)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hT0 10) hY
  have hnoise : 4 * T * eta ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hetaUpper (by positivity : 0 ≤ 4 * T)
    have hb : 4 * T * (T ^ 10)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (pow_pos hT0 10)).2 h4
    exact hh.trans hb
  have hsmall : 3 / Y + 4 * eta + 16 * T * eta ≤ 1 / (2 * T) := by
    have h1 := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 3)
    have h2 := mul_le_mul_of_nonneg_left hetaUpper (by norm_num : (0 : ℝ) ≤ 4)
    have h3 := mul_le_mul_of_nonneg_left hetaUpper (by positivity : 0 ≤ 16 * T)
    have hb : (7 + 16 * T) / T ^ 10 ≤ 1 / (2 * T) := by
      apply (div_le_div_iff₀ (pow_pos hT0 10) (by positivity)).2
      nlinarith
    have he : (7 + 16 * T) / T ^ 10 =
        3 * (T ^ 10)⁻¹ + 4 * (T ^ 10)⁻¹ + 16 * T * (T ^ 10)⁻¹ := by ring
    rw [he] at hb
    have hthree : 3 * (1 / Y) = 3 / Y := by ring
    rw [hthree] at h1
    linarith
  exact ⟨hT0, hY0, hlarge, hsmall, hnoise, h4, h48, h96⟩

/-- Paper: a:weyl-inverse. The full linear case, with `T=delta⁻¹` and exponent ten. -/
theorem linear_inverse_budget (A : Finset ℤ) (T Y eta alpha beta : ℝ)
    (hT : 8 ≤ T) (hY : T ^ 10 ≤ Y) (heta : 0 ≤ eta) (hetaUpper : eta ≤ (T ^ 10)⁻¹)
    (hdense : Y / T ≤ A.card)
    (hA : ∀ n ∈ A, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hnear : ∀ n ∈ A, circleNorm (alpha * n + beta) ≤ eta) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ T ^ 10 ∧
      circleNorm ((r : ℝ) * alpha) ≤ eta * T ^ 10 / Y ∧
      circleNorm ((r : ℝ) * beta) ≤ eta * T ^ 10 := by
  obtain ⟨hT0, hY0, hlarge, hsmall, hnoise, h4, h48, h96⟩ :=
    linear_inverse_numerics T Y eta hT hY heta hetaUpper
  have hd : (1 / T) * Y ≤ A.card := by simpa [one_div, div_eq_mul_inv, mul_comm] using hdense
  have hl : 2 < (1 / T) * Y := by simpa [one_div, div_eq_mul_inv, mul_comm] using hlarge
  have hs : 3 / Y + 4 * eta + 16 * eta / (1 / T) ≤ (1 / T) / 2 := by
    convert hsmall using 1 <;> field_simp <;> ring
  have hn : 4 * eta / (1 / T) ≤ 1 := by convert hnoise using 1 <;> field_simp <;> ring
  obtain ⟨r, hr1, hr, hSlope, hConst⟩ := linear_inverse_core A (1 / T) Y eta alpha beta
    (by positivity) hY0 heta hd hl hs hn hA hnear
  have hr' : (r : ℝ) ≤ 4 * T := by simpa using hr
  have hSlope' : Y * circleNorm ((r : ℝ) * alpha) ≤ 12 * r * eta * T := by simpa using hSlope
  have hConst' : circleNorm ((r : ℝ) * beta) ≤ r * eta + 24 * r * eta * T := by simpa using hConst
  have hb12 := mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ 12 * eta * T)
  have hb24 := mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ 24 * eta * T)
  have hb1 := mul_le_mul_of_nonneg_right hr' heta
  have hbudgetSlope := mul_le_mul_of_nonneg_left h48 heta
  have hbudgetConst := mul_le_mul_of_nonneg_left h96 heta
  refine ⟨r, hr1, hr'.trans h4, ?_, ?_⟩
  · apply (le_div_iff₀ hY0).2
    nlinarith
  · nlinarith

end GelfondSarnak
