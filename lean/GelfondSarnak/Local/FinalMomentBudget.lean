module

public import GelfondSarnak.Local.FiniteMoments

@[expose] public section

/-! # The uniform final exponent after original upper and lower elimination -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace GelfondSarnak.Local

/-- The final exponent loses only the fixed upper moment order. -/
def finalMomentGain (c : ℝ) (n : ℕ) : ℝ := min c (1 / 2) / n

/-- Paper: final roots in b:local-window. The final linear defect
coefficient is positive independently of all digit weights. -/
theorem finalMomentGain_pos {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n) :
    0 < finalMomentGain c n := by
  exact div_pos (lt_min hc (by norm_num)) (Nat.cast_pos.mpr hn)

/-- Paper: final roots in b:local-window. The upper `1/Q` error can
be absorbed uniformly even when the carry defect tends to zero. -/
theorem final_moment_error_budget {Q Γ c K E : ℝ} (hQ : 1 ≤ Q)
    (hΓ : 0 ≤ Γ) (hΓtwo : Γ ≤ 2) (hK : 0 ≤ K) (hE : 0 ≤ E) :
    K * Q ^ (-c * Γ) + E / Q ≤
      (K + E) * Q ^ (-(min c (1 / 2) * Γ)) := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hc : min c (1 / 2 : ℝ) * Γ ≤ c * Γ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hΓ
  have hone : min c (1 / 2 : ℝ) * Γ ≤ 1 := by
    calc
      _ ≤ (1 / 2 : ℝ) * Γ := mul_le_mul_of_nonneg_right (min_le_right _ _) hΓ
      _ ≤ 1 := by linarith
  have hk := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith : -c * Γ ≤ -(min c (1 / 2) * Γ))) hK
  have he : E / Q ≤ E * Q ^ (-(min c (1 / 2) * Γ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)) hE
  calc
    _ ≤ K * Q ^ (-(min c (1 / 2) * Γ)) + E * Q ^ (-(min c (1 / 2) * Γ)) := add_le_add hk he
    _ = _ := by ring

/-- Paper: final roots in b:local-window. A finite original-measure
moment estimate with the full upper error gives a uniform linear-defect
power saving. The measure is not conditioned or renormalized on a good event. -/
theorem final_original_moment_contraction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hnonneg : ∀ x, 0 ≤ f x) (hone : ∀ x, f x ≤ 1)
    {Q Γ c K E M : ℝ} (hQ : 1 ≤ Q) (hΓ : 0 ≤ Γ) (hΓtwo : Γ ≤ 2)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hmass : μ.real univ ≤ M)
    {n : ℕ} (hn : 0 < n)
    (hmoment : (∫ x, f x ^ n ∂μ) ≤ K * Q ^ (-c * Γ) + E / Q) :
    (∫ x, f x ∂μ) ≤ max M (K + E) * Q ^ (-finalMomentGain c n * Γ) := by
  have hroot := finite_measure_power_bound μ f hf hnonneg hone
    (lt_of_lt_of_le zero_lt_one hQ) (add_nonneg hK hE) hn
    (hmoment.trans (final_moment_error_budget hQ hΓ hΓtwo hK hE))
  have heq : -(min c (1 / 2 : ℝ) * Γ) / (n : ℝ) = -finalMomentGain c n * Γ := by
    unfold finalMomentGain
    ring
  rw [heq] at hroot
  exact hroot.trans (mul_le_mul_of_nonneg_right (max_le_max_right (K + E) hmass)
    (Real.rpow_nonneg (by linarith) _))

/-- Paper: b:sp-subs and final roots in b:local-window. The original
`Q^-4` substitution error is also absorbed into the same fixed exponent. -/
theorem final_original_contraction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (hnonneg : ∀ x, 0 ≤ f x) (hone : ∀ x, f x ≤ 1)
    {Q Γ c K E M value : ℝ} (hQ : 1 ≤ Q) (hΓ : 0 ≤ Γ) (hΓtwo : Γ ≤ 2)
    (hc : 0 < c) (hK : 0 ≤ K) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hmass : μ.real univ ≤ M) {n : ℕ} (hn : 0 < n)
    (hmoment : (∫ x, f x ^ n ∂μ) ≤ K * Q ^ (-c * Γ) + E / Q)
    (hvalue : value ≤ (∫ x, f x ∂μ) + M * Q ^ (-4 : ℝ)) :
    value ≤ (max M (K + E) + M) * Q ^ (-finalMomentGain c n * Γ) := by
  have hgain0 := (finalMomentGain_pos hc hn).le
  have hgain : finalMomentGain c n ≤ (1 / 2 : ℝ) := by
    unfold finalMomentGain
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (min_le_right _ _).trans (by nlinarith)
  have hbudget : finalMomentGain c n * Γ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hgain hΓ).trans (by linarith)
  have he := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith : (-4 : ℝ) ≤ -finalMomentGain c n * Γ)) hM
  have hroot := final_original_moment_contraction μ f hf hnonneg hone hQ hΓ hΓtwo hK hE hmass hn hmoment
  calc
    value ≤ (∫ x, f x ∂μ) + M * Q ^ (-4 : ℝ) := hvalue
    _ ≤ max M (K + E) * Q ^ (-finalMomentGain c n * Γ) + M * Q ^ (-finalMomentGain c n * Γ) := add_le_add hroot he
    _ = _ := by ring

end GelfondSarnak.Local
