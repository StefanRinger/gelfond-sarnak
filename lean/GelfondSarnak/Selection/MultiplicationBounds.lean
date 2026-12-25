module

public import GelfondSarnak.Selection.ClosedMultiplicationGeometry

@[expose] public section

/-! # Explicit constants for the power-related lower-window selection -/

noncomputable section

namespace GelfondSarnak

open Classical

/-- Paper: `b:sp-lowerdraw`, the exact piece-count estimate has the required `Δ²/σ` scale. -/
theorem multiplication_intersection_error_bound {Q R σ C : ℝ}
    (hQ : 2 ≤ Q) (hRQ : Q ≤ R) (hR8 : R ≤ Q ^ 8)
    (hσ : 1 / Q ≤ σ) (hσone : σ ≤ 1) (hC : 0 ≤ C) :
    (σ / Q + 2 / R) * (σ / Q) + (R * (σ / Q) + 2) * (C / Q ^ 15) ≤
      (3 + 3 * C) * σ / Q ^ 2 := by
  have hQpos : 0 < Q := by linarith
  have hRpos : 0 < R := hQpos.trans_le hRQ
  have hQone : 1 ≤ Q := by linarith
  have hσpos : 0 < σ := (one_div_pos.2 hQpos).trans_le hσ
  have hΔ : 0 < σ / Q := div_pos hσpos hQpos
  have hRinv : 2 / R ≤ 2 / Q := div_le_div_of_nonneg_left (by norm_num) hQpos hRQ
  have hmain : (σ / Q + 2 / R) * (σ / Q) ≤ 3 * σ / Q ^ 2 := by
    calc
      _ ≤ (σ / Q + 2 / Q) * (σ / Q) := mul_le_mul_of_nonneg_right (by linarith) hΔ.le
      _ = (σ + 2) * (σ / Q ^ 2) := by field_simp <;> ring
      _ ≤ 3 * (σ / Q ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hpiece : R * (σ / Q) + 2 ≤ 3 * Q ^ 7 := by
    have hRσ : R * (σ / Q) ≤ Q ^ 8 * (1 / Q) :=
      mul_le_mul hR8 (div_le_div_of_nonneg_right hσone hQpos.le) hΔ.le (by positivity)
    have heq : Q ^ 8 * (1 / Q) = Q ^ 7 := by field_simp <;> ring
    rw [heq] at hRσ
    have hpow : 1 ≤ Q ^ 7 := one_le_pow₀ hQone
    linarith
  have hpow : Q ^ 2 ≤ σ * Q ^ 8 := by
    have hσQ : 1 ≤ σ * Q := (div_le_iff₀ hQpos).1 hσ
    have h78 : Q ^ 2 ≤ Q ^ 7 := pow_le_pow_right₀ hQone (by decide)
    have hm := mul_le_mul_of_nonneg_right hσQ (show 0 ≤ Q ^ 7 by positivity)
    nlinarith
  have hinv : 1 / Q ^ 8 ≤ σ / Q ^ 2 := by
    apply (div_le_div_iff₀ (pow_pos hQpos 8) (pow_pos hQpos 2)).2
    simpa only [one_mul] using hpow
  have herr : (R * (σ / Q) + 2) * (C / Q ^ 15) ≤ 3 * C * σ / Q ^ 2 := by
    calc
      _ ≤ (3 * Q ^ 7) * (C / Q ^ 15) := mul_le_mul_of_nonneg_right hpiece (by positivity)
      _ = (3 * C) * (1 / Q ^ 8) := by field_simp <;> ring
      _ ≤ (3 * C) * (σ / Q ^ 2) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  calc
    _ ≤ 3 * σ / Q ^ 2 + 3 * C * σ / Q ^ 2 := add_le_add hmain herr
    _ = _ := by ring

/-- Paper: `b:sp-lowerdraw`, normalization by a tent mean at least `Δ/2` gives the required arc
scale. -/
theorem multiplication_normalized_error_bound {Q σ C μ E : ℝ}
    (hQ : 0 < Q) (hσ : 0 < σ) (hC : 0 ≤ C) (hμ : σ / Q / 2 ≤ μ)
    (hE : E ≤ (3 + 3 * C) * σ / Q ^ 2) :
    E / μ ≤ 6 * (1 + C) / Q := by
  have hμpos : 0 < μ := (by positivity : 0 < σ / Q / 2).trans_le hμ
  apply (div_le_iff₀ hμpos).2
  apply hE.trans
  calc
    _ = (6 * (1 + C) / Q) * (σ / Q / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hμ (by positivity)

/-- Paper: `b:sp-lowerdraw`, the geometric alternative with exact finite-law probability and
explicit error constant. -/
theorem power_related_arc_probability_le {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (x : ι → UnitAddCircle) {Q R : ℕ} (hQ : 2 ≤ Q)
    (hRQ : Q ≤ R) (hR8 : R ≤ Q ^ 8) (I J : ArcSet) {σ C : ℝ}
    (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1) (hC : 0 ≤ C)
    (hI : I.length = σ / Q) (hJ : J.length = σ / Q)
    (hdisc : ∀ A : ArcSet,
      p.real (fun i => if x i ∈ A.carrier then 1 else 0) ≤ A.length + C / (Q : ℝ) ^ 15) :
    p.real (fun i => if x i ∈ I.carrier ∧ R • x i ∈ J.carrier then 1 else 0) ≤
      (3 + 3 * C) * σ / (Q : ℝ) ^ 2 := by
  have hR : 0 < R := lt_of_lt_of_le (by omega : 0 < Q) hRQ
  have hh := multiplication_equal_arcs_probability_le p x hR I J hI hJ (show 0 ≤ C / (Q : ℝ) ^ 15 by positivity) hdisc
  exact hh.trans (multiplication_intersection_error_bound
    (by exact_mod_cast hQ) (by exact_mod_cast hRQ) (by exact_mod_cast hR8) hσ hσone hC)

end GelfondSarnak
