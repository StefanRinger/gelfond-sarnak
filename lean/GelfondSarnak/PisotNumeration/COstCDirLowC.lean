import GelfondSarnak.PisotNumeration.COstCDirLowB

/-!
# c:ostrowski-directions: the low-height slopes `L_{h_r} v_i`, `2 ≤ r < 100`

Assembly of the low-height case from `costc_low_lower` (box mass `≥ Δ²/16`) and
`costc_low_upper_g` / `costc_low_upper_indep` (conditional arc mass): the direction law has
`Pr((p − p')v ∈ I) ≤ 2000 (A+1) σ^{-2} Δ` (paper: "`O(σ^{-2} Δ)`, since `q_h ≥ Q²`").
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

noncomputable section

variable {A : ℕ} {a : ℕ → ℕ} {Q σ : ℝ} {H : ℕ} {ι : Type} {v : ι → ℝ} {g : ι}

theorem costc_dirLaw_mono {κ : Type} {P : ℕ} {w : κ → ℝ} {v₀ Δ B B' : ℝ}
    (h : DirLaw P w v₀ Δ B) (hB : B ≤ B') : DirLaw P w v₀ Δ B' := by
  obtain ⟨E, h1, h2, h3, h4⟩ := h
  exact ⟨E, h1, h2, h3, fun b => (h4 b).trans hB⟩

theorem costc_hres1 (ht : DirTests a Q H v g) (i : ι) :
    ∀ k : ℤ, k ≠ 0 → |(k : ℝ)| ≤ Q ^ (600 : ℝ) → Q ^ (-3000 : ℝ) ≤ dZ (k * v i) :=
  fun k hk hk' => ht.1 i k hk hk'

theorem costc_hres2 (ht : DirTests a Q H v g) (i : ι) (hig : i ≠ g) :
    ∀ k₀ k₁ : ℤ, (k₀ ≠ 0 ∨ k₁ ≠ 0) → |(k₀ : ℝ)| ≤ Q ^ (600 : ℝ) →
      |(k₁ : ℝ)| ≤ Q ^ (600 : ℝ) → Q ^ (-3000 : ℝ) ≤ dZ (k₀ * v i + k₁ * v g) := by
  intro k₀ k₁ hk h0 h1
  by_cases hk₀ : k₀ = 0
  · have hk₁ : k₁ ≠ 0 := by tauto
    have := ht.1 g k₁ hk₁ h1
    simpa [hk₀, costc_distZ_eq] using this
  · by_cases hk₁ : k₁ = 0
    · have := ht.1 i k₀ hk₀ h0
      simpa [hk₁, costc_distZ_eq] using this
    · exact ht.2.1 i hig k₀ k₁ hk₀ h0 hk₁ h1

/-- The heights `h_r`, `2 ≤ r ≤ 99`: `Q² ≤ q_h ≤ (A+1) Q^{99}`, `q_{h−1} ≤ q_h` coprime. -/
theorem costc_low_setup (hb : Bounded a A) (hQ : 100 * ((A : ℝ) + 1) ≤ Q) (r : ℕ)
    (hr2 : 2 ≤ r) (hr : r ≤ 99) :
    Q ^ 2 ≤ (q a (costcFirst a (Q ^ r)) : ℝ) ∧
      (q a (costcFirst a (Q ^ r)) : ℝ) ≤ ((A : ℝ) + 1) * Q ^ (99 : ℝ) ∧
      qPrev a (costcFirst a (Q ^ r)) ≤ q a (costcFirst a (Q ^ r)) ∧
      Nat.Coprime (qPrev a (costcFirst a (Q ^ r))) (q a (costcFirst a (Q ^ r))) := by
  have hA : (1 : ℝ) ≤ (A : ℝ) + 1 := by linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)]
  have hQone : 1 ≤ Q := by nlinarith
  have hQ2r : Q ^ 2 ≤ Q ^ r := pow_le_pow_right₀ hQone hr2
  have hQ2 : 1 < Q ^ 2 := by nlinarith
  obtain ⟨j, hj, hj1, hj2⟩ := costc_first_spec hb (X := Q ^ r) (by linarith)
  rw [hj]
  refine ⟨hQ2r.trans hj1, ?_, cost_qPrev_le hb _, ?_⟩
  · have h1 : (q a (j + 1) : ℝ) ≤ ((A : ℝ) + 1) * q a j := by
      exact_mod_cast cost_q_succ_le hb j
    have h2 : Q ^ r ≤ Q ^ (99 : ℝ) := by
      rw [show (99 : ℝ) = ((99 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ hQone hr
    nlinarith
  · have := cost_coprime_q_qPrev (a := a) (j + 1)
    exact (Nat.isCoprime_iff_coprime.1 this).symm

/-- The ratio bound of the low-height case. -/
theorem costc_low_ratio {Q σ qh A₁ : ℝ} (hQ0 : 0 < Q) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hqh : Q ^ 2 ≤ qh) (hA₁ : 0 ≤ A₁) :
    8 * A₁ * (5 * (σ / Q) ^ 3 + 10 * (σ / Q) / qh) / ((σ / Q) ^ 2 / 16) ≤
      2000 * A₁ * σ ^ (-2 : ℤ) * (σ / Q) := by
  have hq0 : 0 < qh := lt_of_lt_of_le (by positivity) hqh
  have e1 : 8 * A₁ * (5 * (σ / Q) ^ 3 + 10 * (σ / Q) / qh) / ((σ / Q) ^ 2 / 16) =
      128 * A₁ * (5 * σ ^ 2 + 10 * (Q ^ 2 / qh)) / (σ * Q) := by
    field_simp; ring
  have e2 : 2000 * A₁ * σ ^ (-2 : ℤ) * (σ / Q) = 2000 * A₁ / (σ * Q) := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : σ ^ 2 ≤ 1 := by nlinarith
  have h2 : Q ^ 2 / qh ≤ 1 := by rw [div_le_one hq0]; exact hqh
  nlinarith

/-- Paper: c:ostrowski-directions, the slope `w = L_{h_r} v_i`, `2 ≤ r ≤ 99`. -/
theorem costc_case_low (hb : Bounded a A) (hQ : 100 * ((A : ℝ) + 1) ≤ Q)
    (hσ1 : Q ^ (-(1 / 10) : ℝ) ≤ σ) (hσ2 : σ ≤ 1) (ht : DirTests a Q H v g) (r : ℕ)
    (hr2 : 2 ≤ r) (hr : r ≤ 99) (i : ι) :
    DirLaw (costcP Q) (costcL a (costcFirst a (Q ^ r)) (v i)) (v g) (σ / Q)
      (2000 * ((A : ℝ) + 1) * σ ^ (-2 : ℤ) * (σ / Q)) := by
  obtain ⟨hΔ0, _, hΔ100, hΔQ, hN1, hN2, _⟩ := costc_dir_num hQ hσ1 hσ2
  obtain ⟨hqQ, hqA, hqp, hcop⟩ := costc_low_setup hb hQ r hr2 hr
  set Δ := σ / Q with hΔ
  set h := costcFirst a (Q ^ r) with hh
  set qh := q a h with hqh
  set qp := qPrev a h with hqpdef
  have hA : (1 : ℝ) ≤ (A : ℝ) + 1 := by linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)]
  have hQ1 : 100 ≤ Q := by nlinarith
  have hQone : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hσ0 : 0 < σ := by
    have := hΔ0; rw [hΔ] at this; exact (div_pos_iff_of_pos_right hQ0).1 this
  have hqh1 : (1 : ℝ) ≤ qh := by nlinarith
  have hqh3 : 3 ≤ qh := by
    have : (3 : ℝ) ≤ qh := by nlinarith
    exact_mod_cast this
  have hqhΔ : 1 / (qh : ℝ) ≤ Δ := le_trans (one_div_le_one_div_of_le (by positivity) hqQ) hΔQ
  set P := costcP Q with hPdef
  have hP := costcP_ge (Q := Q)
  have hP0 := costcP_pos hQone
  have hΔ3 : Δ ^ 3 ≤ Δ := by
    have : Δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_pos hΔ0 3]
  -- the box in coordinates
  have hE : (Finset.Icc 1 P).filter
      (fun p : ℕ => ∀ k, dZ ((p : ℝ) * costcL a h (v i) k) ≤ Δ / 2) =
      (Finset.Icc 1 P).filter (fun p : ℕ =>
        dZ ((qh : ℝ) * ((p : ℝ) * v i)) ≤ Δ / 2 ∧ dZ ((qp : ℝ) * ((p : ℝ) * v i)) ≤ Δ / 2) := by
    refine Finset.filter_congr fun p _ => ?_
    have e0 : (p : ℝ) * costcL a h (v i) 0 = (qp : ℝ) * ((p : ℝ) * v i) := by
      simp [costcL, lvec, hqpdef]; ring
    have e1 : (p : ℝ) * costcL a h (v i) 1 = (qh : ℝ) * ((p : ℝ) * v i) := by
      simp [costcL, lvec, hqh]; ring
    rw [Fin.forall_fin_two, e0, e1]
    exact and_comm
  -- the discrepancy of `p v_i`
  have cnt1 := costc_count1 hQone (bx := 7000) (by norm_num) hP (v i) (costc_hres1 ht i)
  have hqε : (qh : ℝ) * (22 * Q ^ (-300 : ℝ)) ≤ Δ ^ 3 / 100 := by
    have : (qh : ℝ) * (22 * Q ^ (-300 : ℝ)) ≤
        22 * Q ^ (-300 : ℝ) * (((A : ℝ) + 1) * Q ^ (99 : ℝ)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hqA (by positivity)
    linarith
  have hε' : 22 * Q ^ (-300 : ℝ) ≤ Δ ^ 3 / 100 := by
    have : 22 * Q ^ (-300 : ℝ) ≤ (qh : ℝ) * (22 * Q ^ (-300 : ℝ)) := by
      have := Real.rpow_pos_of_pos hQ0 (-300 : ℝ); nlinarith
    linarith
  have h1 : Δ ^ 2 / 16 * P ≤ (((Finset.Icc 1 P).filter
      (fun p : ℕ => ∀ k, dZ ((p : ℝ) * costcL a h (v i) k) ≤ Δ / 2)).card : ℝ) := by
    rw [hE]
    exact costc_low_lower hP0 (by omega) hqp hcop hΔ0 hΔ100 (v i) cnt1 (by linarith)
  by_cases hig : i = g
  · subst hig
    set c := 1 / (8 * ((A : ℝ) + 1)) with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; linarith
    have h2 : ∀ b' : ℝ, ((((Finset.Icc 1 P).filter
        (fun p : ℕ => ∀ k, dZ ((p : ℝ) * costcL a h (v i) k) ≤ Δ / 2)).filter
          (fun p : ℕ => Int.fract ((p : ℝ) * v i - b') < Δ)).card : ℝ) ≤
        (8 * ((A : ℝ) + 1) * (5 * Δ ^ 3 + 10 * Δ / qh)) * P := by
      intro b'
      rw [hE]
      have := costc_low_upper_g hP0 hqh3 hqp hΔ0 hΔ100 hc0 hc1
        (fun m hm hmq => costc_dZ_ratio_ge hb h m hm hmq) (v i) cnt1 hqε hε' b'
      have e : 1 / c = 8 * ((A : ℝ) + 1) := by rw [hc]; field_simp
      rwa [e] at this
    have hlaw := costc_dirLaw_of_counts hP0 (costcL a h (v i)) (v i) Δ (Δ ^ 2 / 16)
      (8 * ((A : ℝ) + 1) * (5 * Δ ^ 3 + 10 * Δ / qh)) (by positivity) h1 h2
    exact costc_dirLaw_mono hlaw (costc_low_ratio hQ0 hσ0 hσ2 hqQ (by positivity))
  · have cnt2 := costc_count2 hQone (a := 600) (bx := 7000) (by norm_num) (by norm_num) hP
      (v i) (v g) (costc_hres2 ht i hig)
    have hqε₂ : (qh : ℝ) * (52 * Q ^ (-(600 / 2) : ℝ)) ≤ Δ ^ 3 / 100 := by
      rw [show (-(600 / 2) : ℝ) = -300 by norm_num]
      have : (qh : ℝ) * (52 * Q ^ (-300 : ℝ)) ≤
          52 * Q ^ (-300 : ℝ) * (((A : ℝ) + 1) * Q ^ (99 : ℝ)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hqA (by positivity)
      linarith
    have hε₂ : 52 * Q ^ (-(600 / 2) : ℝ) ≤ Δ ^ 3 / 100 := by
      have : 52 * Q ^ (-(600 / 2) : ℝ) ≤ (qh : ℝ) * (52 * Q ^ (-(600 / 2) : ℝ)) := by
        have := Real.rpow_pos_of_pos hQ0 (-(600 / 2) : ℝ); nlinarith
      linarith
    have h2 : ∀ b' : ℝ, ((((Finset.Icc 1 P).filter
        (fun p : ℕ => ∀ k, dZ ((p : ℝ) * costcL a h (v i) k) ≤ Δ / 2)).filter
          (fun p : ℕ => Int.fract ((p : ℝ) * v g - b') < Δ)).card : ℝ) ≤ 12 * Δ ^ 3 * P := by
      intro b'
      rw [hE]
      exact costc_low_upper_indep hP0 (by omega) hqp hcop hΔ0 hΔ100 hqhΔ (v i) (v g) cnt2
        hqε₂ hε₂ b'
    have hlaw := costc_dirLaw_of_counts hP0 (costcL a h (v i)) (v g) Δ (Δ ^ 2 / 16)
      (12 * Δ ^ 3) (by positivity) h1 h2
    refine costc_dirLaw_mono hlaw ?_
    have e : 12 * Δ ^ 3 / (Δ ^ 2 / 16) = 192 * Δ := by field_simp; ring
    rw [e]
    have hs : 1 ≤ σ ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat]
      exact one_le_inv_iff₀.2 ⟨by positivity, by nlinarith⟩
    have h4 : 1 ≤ ((A : ℝ) + 1) * σ ^ (-2 : ℤ) := one_le_mul_of_one_le_of_one_le hA hs
    have h5 : (192 : ℝ) ≤ 2000 * (((A : ℝ) + 1) * σ ^ (-2 : ℤ)) := by linarith
    calc 192 * Δ ≤ 2000 * (((A : ℝ) + 1) * σ ^ (-2 : ℤ)) * Δ :=
          mul_le_mul_of_nonneg_right h5 hΔ0.le
      _ = 2000 * ((A : ℝ) + 1) * σ ^ (-2 : ℤ) * Δ := by ring

end

end GelfondSarnak.PisotNumeration.COst
