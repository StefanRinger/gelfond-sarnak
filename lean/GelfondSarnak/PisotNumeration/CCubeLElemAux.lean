import GelfondSarnak.PisotNumeration.CCubeLOff

/-!
# Arithmetic lemmas for one list element (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube` (the final bookkeeping): the shift of
the scale `W ↦ W − w₀` absorbing the Fourier constant `C_F`, the conversion
`exp(−aWt) = Q^{−(a/log β) t}`, monotonicity of `Q^{−x}`, and small facts on changes and
physical points.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ}

theorem ccubeL_rpow_shift (hβ0 : 0 < β) {W w₀ : ℕ} (hw : w₀ ≤ W) (x : ℝ) :
    ((β : ℝ) ^ (W - w₀)) ^ (-x) = ((β : ℝ) ^ W) ^ (-x) * ((β : ℝ) ^ w₀) ^ x := by
  have e : (β : ℝ) ^ W = β ^ (W - w₀) * β ^ w₀ := by rw [← pow_add, Nat.sub_add_cancel hw]
  rw [e, Real.mul_rpow (by positivity) (by positivity), mul_assoc, ← Real.rpow_add
    (by positivity), neg_add_cancel, Real.rpow_zero, mul_one]

theorem ccubeL_rpow_le {Q t c x K : ℝ} (hQ : 1 ≤ Q) (_ht : 0 ≤ t) (ht1 : t ≤ 1) (hc : 0 ≤ c)
    (hx : c ≤ x) (hK : 0 ≤ K) : K * Q ^ (-x) ≤ K * Q ^ (-(c * t)) := by
  refine mul_le_mul_of_nonneg_left (ccube_rpow_neg_mono hQ ?_) hK
  nlinarith

theorem ccubeL_exp_rpow (hβ : 1 < β) (a t : ℝ) (W : ℕ) :
    Real.exp (-(a * W * t)) = ((β : ℝ) ^ W) ^ (-(a / Real.log β * t)) := by
  have hlog : 0 < Real.log β := Real.log_pos hβ
  rw [Real.rpow_def_of_pos (pow_pos (by linarith) _), Real.log_pow]
  congr 1
  field_simp

/-- `exp(−2N₀t) ≤ e^{δ+2} exp(−(δ/(A₀G))Wt)` for `N₀ = ⌊δN/2⌋`, `N = ⌊W/(A₀G)⌋`. -/
theorem ccubeL_exp_N₀ {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ht1 : t ≤ 1) {W A G : ℕ}
    (hAG : 0 < A * G) :
    Real.exp (-2 * (⌊δ * ((W / (A * G) : ℕ) : ℝ) / 2⌋₊ : ℕ) * t) ≤
      Real.exp (δ + 2) * Real.exp (-(δ / (A * G) * W * t)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set N : ℕ := W / (A * G)
  have hAG' : (0 : ℝ) < (A * G : ℕ) := by exact_mod_cast hAG
  have hN : (W : ℝ) / (A * G : ℕ) - 1 ≤ N := by
    have h1 : W < N * (A * G) + A * G := Nat.lt_div_mul_add hAG
    have h2 : (W : ℝ) < ((N : ℝ) + 1) * (A * G : ℕ) := by
      have : (W : ℝ) < (N : ℝ) * (A * G : ℕ) + (A * G : ℕ) := by exact_mod_cast h1
      linarith
    rw [div_sub_one hAG'.ne', div_le_iff₀ hAG']
    linarith
  have hfl : δ * N / 2 - 1 ≤ (⌊δ * (N : ℝ) / 2⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (δ * (N : ℝ) / 2)
    linarith
  have hδN : δ * ((W : ℝ) / (A * G : ℕ)) ≤ δ * N + δ := by nlinarith
  push_cast at hδN ⊢
  have e : δ / (A * G) * W = δ * ((W : ℝ) / (A * G)) := by ring
  rw [e]
  nlinarith

variable [Fact (IsIntegral ℤ β)]

theorem ccubeL_nsmul_physPoint (n : ℕ) (s : ℝ) :
    n • physPoint β s = physPoint β (n * s) := by
  funext k; simp [physPoint, nsmul_eq_mul]; ring

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeL_change_mono {n n' : ℕ} {e : ℕ × List ℕ × List ℕ} (h : CCubeKChange β n e)
    (hn : n ≤ n') : CCubeKChange β n' e :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hn⟩


/-- Absorbing the Fourier constant `C_F` by the shift `W ↦ W − w₀`. -/
theorem ccubeL_fourier_shift (hβ : 1 < β) {ν : Measure (CTorV β)} {W w₀ : ℕ} (hw : w₀ ≤ W)
    {η CF : ℝ} (hη : 0 ≤ η) (hCF : CF ≤ (β : ℝ) ^ w₀)
    (h : CCubeFourierSmall β ν ((β : ℝ) ^ W) η CF) :
    CTorFourierSmall ν ((β : ℝ) ^ (W - w₀)) η := by
  have hβ0 : 0 < β := by linarith
  intro k hk hkQ
  have hle : ((β : ℝ) ^ (W - w₀)) ^ η ≤ ((β : ℝ) ^ W) ^ η :=
    Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hβ.le (Nat.sub_le _ _)) hη
  refine (h k hk (hkQ.trans hle)).trans ?_
  rw [ccubeL_rpow_shift hβ0 hw (5 : ℝ)]
  have h1 : CF ≤ ((β : ℝ) ^ w₀) ^ (5 : ℝ) := by
    refine hCF.trans ?_
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : (1 : ℝ) ≤ β ^ w₀ := one_le_pow₀ hβ.le
    calc (β : ℝ) ^ w₀ = (β ^ w₀) ^ 1 := (pow_one _).symm
      _ ≤ (β ^ w₀) ^ 5 := pow_le_pow_right₀ this (by norm_num)
  have h2 : 0 ≤ ((β : ℝ) ^ W) ^ (-5 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [mul_comm (((β : ℝ) ^ W) ^ (-5 : ℝ))]
  exact mul_le_mul_of_nonneg_right h1 h2

end GelfondSarnak.PisotNumeration
