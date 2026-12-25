import GelfondSarnak.PisotNumeration.CCubeLHits

/-!
# Arithmetic lemmas for the external success set (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube` (the parameter choices of the external
success set): eventual smallness of `C·Q^{−c}`, the rescaled displacements, and the open
neighbourhoods `{p : dist(p_i, q_i) < r}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ}

theorem ccubeL_eventually_small (hβ : 1 < β) (C c : ℝ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ U₀ : ℕ, ∀ U : ℕ, U₀ ≤ U → C * ((β : ℝ) ^ U) ^ (-c) ≤ ε := by
  have hβ0 : 0 < β := by linarith
  set b : ℝ := β ^ (-c) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hβ0 _
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg hβ (neg_lt_zero.2 hc)
  have he : ∀ U : ℕ, ((β : ℝ) ^ U) ^ (-c) = b ^ U := by
    intro U
    rw [← Real.rpow_natCast β U, ← Real.rpow_mul hβ0.le, mul_comm, Real.rpow_mul_natCast hβ0.le]
  by_cases hC : C ≤ 0
  · exact ⟨0, fun U _ => by rw [he]; nlinarith [pow_pos hb0 U]⟩
  · push Not at hC
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hb1
    refine ⟨n, fun U hU => ?_⟩
    rw [he]
    have h1 : b ^ U ≤ b ^ n := pow_le_pow_of_le_one hb0.le hb1.le hU
    have h2 : C * b ^ U ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (h1.trans hn.le) hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at h2

theorem ccubeL_rpow10 (hβ0 : 0 < β) (U : ℕ) :
    ((β : ℝ) ^ U) ^ (-10 : ℝ) = 1 / β ^ (10 * U) := by
  rw [Real.rpow_neg (by positivity), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← pow_mul, one_div, mul_comm]

theorem ccubeL_aux_up (hβ : 1 < β) {Δ Ss : ℝ} (hΔ : 0 ≤ Δ) (hSs : 0 ≤ Ss) {d U NΔ : ℕ}
    (h : Δ * Ss < β ^ NΔ) :
    |-(β ^ d * (Δ / β ^ (d + 10 * U + NΔ)))| * Ss ≤ 1 * ((β : ℝ) ^ U) ^ (-10 : ℝ) := by
  have hβ0 : 0 < β := by linarith
  have h1 : 0 < β ^ d := pow_pos hβ0 _
  have h2 : 0 < β ^ (10 * U) := pow_pos hβ0 _
  have h3 : 0 < β ^ NΔ := pow_pos hβ0 _
  rw [ccubeL_rpow10 hβ0, one_mul, abs_neg, abs_of_nonneg (by positivity), pow_add, pow_add]
  have e : β ^ d * (Δ / (β ^ d * β ^ (10 * U) * β ^ NΔ)) * Ss =
      (Δ * Ss / β ^ NΔ) / β ^ (10 * U) := by
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ h2.le
  rw [div_le_one h3]; exact h.le

theorem ccubeL_pow_div (hβ0 : 0 < β) (Δ : ℝ) (k n : ℕ) :
    β ^ (k + n) * (Δ / β ^ k) = β ^ n * Δ := by
  have : 0 < β ^ k := pow_pos hβ0 _
  rw [pow_add]; field_simp

theorem ccubeL_pow_div' (hβ0 : 0 < β) (Δ : ℝ) (u a : ℕ) :
    β ^ u * (Δ / β ^ (u + a)) = Δ / β ^ a := by
  have : 0 < β ^ u := pow_pos hβ0 _
  have : 0 < β ^ a := pow_pos hβ0 _
  rw [pow_add]; field_simp

theorem ccubeL_aux_sm (hβ : 1 < β) {Δ m : ℝ} (hm : 0 < m) (hΔ : 0 ≤ Δ) {a b n₁ n₂ : ℕ}
    (ha : n₂ ≤ a) (hb : n₁ ≤ b) (h1 : 2 / m < β ^ n₁) (h2 : 2 * Δ / m < β ^ n₂) :
    Δ / β ^ a + 1 / β ^ b < m := by
  have hβ0 : 0 < β := by linarith
  have hpa : β ^ n₂ ≤ β ^ a := pow_le_pow_right₀ hβ.le ha
  have hpb : β ^ n₁ ≤ β ^ b := pow_le_pow_right₀ hβ.le hb
  have hn₁ : 0 < β ^ n₁ := pow_pos hβ0 _
  have hn₂ : 0 < β ^ n₂ := pow_pos hβ0 _
  have e1 : Δ / β ^ a ≤ m / 2 := by
    rw [div_le_iff₀ (lt_of_lt_of_le hn₂ hpa)]
    rw [div_lt_iff₀ hm] at h2
    nlinarith
  have e2 : 1 / β ^ b < m / 2 := by
    rw [div_lt_iff₀ (lt_of_lt_of_le hn₁ hpb)]
    rw [div_lt_iff₀ hm] at h1
    nlinarith
  linarith

theorem ccubeL_aux_sm2 (hβ : 1 < β) {m : ℝ} (hm : 0 < m) {b n₁ : ℕ} (hb : n₁ ≤ b)
    (h : 1 / m < β ^ n₁) : 1 / β ^ b < m := by
  have hβ0 : 0 < β := by linarith
  have hpb : β ^ n₁ ≤ β ^ b := pow_le_pow_right₀ hβ.le hb
  have hn₁ : 0 < β ^ n₁ := pow_pos hβ0 _
  rw [div_lt_iff₀ (lt_of_lt_of_le hn₁ hpb)]
  rw [div_lt_iff₀ hm] at h
  nlinarith

variable [Fact (IsIntegral ℤ β)]

theorem ccubeL_nbhd_isOpen (q : CTorV β) (r : ℝ) :
    IsOpen {p : CTorV β | ∀ i, dist (p i) (q i) < r} := by
  have : {p : CTorV β | ∀ i, dist (p i) (q i) < r} =
      ⋂ i, (fun p : CTorV β => p i) ⁻¹' Metric.ball (q i) r := by
    ext p; simp [Metric.mem_ball]
  rw [this]
  exact isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage (continuous_apply i)

/-- The bound `B'ρ^M·D ≤ β^{−10U}` for `M` large. -/
theorem ccubeL_exists_M {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    {t : ℝ} (ht : 0 < t) : ∃ M : ℕ, B * ρ ^ M * D ≤ t := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos ht (by positivity : (0 : ℝ) < B * D + 1))
    hρ1
  refine ⟨M, ?_⟩
  have h1 : 0 ≤ ρ ^ M := pow_nonneg hρ0 _
  rw [lt_div_iff₀ (by positivity)] at hM
  nlinarith

end GelfondSarnak.PisotNumeration
