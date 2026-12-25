import GelfondSarnak.PisotNumeration.COstCDirWrap

/-!
# c:ostrowski-directions: the independent and large-height slopes

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-directions`: "Fejér approximation
gives discrepancy `O(Q^{-300})` for `p v_i` and for `(p v_i, p v)` when `i ≠ g`, using cutoff
`Q^{600}`. For `r ≥ 100`, cutoff `Q^{30}` gives discrepancy `O(Q^{-15})` for
`(p L_{h_r} v_i, p v)`, including `i = g`. … Condition uniform `p` on this box. The independent
and large-height cases give conditional target-arc mass `O(Δ)`."

* `costc_case_indep`: the slope `w = v_i`, `i ≠ g`, with `Pr((p−p')v ∈ I) ≤ 6Δ`;
* `costc_case_high`: the slope `w = L_{h_r} v_i`, `100 ≤ r ≤ H`, with `Pr((p−p')v ∈ I) ≤ 10Δ`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot Matrix

noncomputable section

variable {A : ℕ} {a : ℕ → ℕ} {Q σ : ℝ} {H : ℕ} {ι : Type} {v : ι → ℝ} {g : ι}

theorem costcP_ge {Q : ℝ} : Q ^ (7000 : ℝ) ≤ (costcP Q : ℝ) := Nat.le_ceil _

theorem costcP_pos {Q : ℝ} (hQ : 1 ≤ Q) : 0 < costcP Q := by
  have h1 : (0 : ℝ) < Q ^ (7000 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have := (costcP_ge (Q := Q))
  exact_mod_cast lt_of_lt_of_le h1 this

/-- Paper: c:ostrowski-directions, the slope `w = v_i`, `i ≠ g`. -/
theorem costc_case_indep (hQ : 100 * ((A : ℝ) + 1) ≤ Q) (hσ1 : Q ^ (-(1 / 10) : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht : DirTests a Q H v g) (i : ι) (hig : i ≠ g) :
    DirLaw (costcP Q) (fun _ : Fin 1 => v i) (v g) (σ / Q) (6 * (σ / Q)) := by
  obtain ⟨hΔ0, _, hΔ100, _, _, hN2, _⟩ := costc_dir_num hQ hσ1 hσ2
  set Δ := σ / Q with hΔ
  have hA : (1 : ℝ) ≤ (A : ℝ) + 1 := by linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)]
  have hQone : 1 ≤ Q := by nlinarith
  have hQ0 : 0 < Q := by linarith
  set P := costcP Q with hPdef
  have hP := costcP_ge (Q := Q)
  have hP0 := costcP_pos hQone
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  -- the error
  have hε : 52 * Q ^ (-(600 / 2) : ℝ) ≤ Δ ^ 3 / 100 := by
    have h99 : 1 ≤ ((A : ℝ) + 1) * Q ^ (99 : ℝ) := by
      have := Real.one_le_rpow hQone (show (0 : ℝ) ≤ 99 by norm_num); nlinarith
    have : 52 * Q ^ (-300 : ℝ) ≤ 52 * Q ^ (-300 : ℝ) * (((A : ℝ) + 1) * Q ^ (99 : ℝ)) := by
      have := Real.rpow_pos_of_pos hQ0 (-300 : ℝ); nlinarith
    rw [show (-(600 / 2) : ℝ) = -300 by norm_num]
    linarith
  have hΔ3 : Δ ^ 3 ≤ Δ ^ 2 := pow_le_pow_of_le_one hΔ0.le (by linarith) (by norm_num)
  have hΔ2 : Δ ^ 2 ≤ Δ := by nlinarith
  -- nonresonance
  have hres : ∀ k₀ k₁ : ℤ, (k₀ ≠ 0 ∨ k₁ ≠ 0) → |(k₀ : ℝ)| ≤ Q ^ (600 : ℝ) →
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
  have cnt := costc_count2 hQone (a := 600) (bx := 7000) (by norm_num) (by norm_num) hP
    (v i) (v g) hres
  -- lower bound for the box
  have h1 : Δ / 2 * P ≤ (((Finset.Icc 1 P).filter
      (fun p : ℕ => ∀ k : Fin 1, dZ ((p : ℝ) * v i) ≤ Δ / 2)).card : ℝ) := by
    have hc := cnt (-(Δ / 2)) 0 Δ 1 hΔ0.le (by linarith) zero_le_one le_rfl
    have hsub : ((Finset.Icc 1 P).filter (fun p : ℕ =>
        Int.fract ((p : ℝ) * v i - -(Δ / 2)) < Δ ∧ Int.fract ((p : ℝ) * v g - 0) < 1)) ⊆
        (Finset.Icc 1 P).filter (fun p : ℕ => ∀ k : Fin 1, dZ ((p : ℝ) * v i) ≤ Δ / 2) := by
      intro p hp
      obtain ⟨hp1, hp2, _⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨hp1, fun _ => costc_dZ_of_fract hp2⟩
    have hcard := Nat.cast_le (α := ℝ) |>.2 (Finset.card_le_card hsub)
    have hl := (abs_le.1 hc).1
    rw [mul_one, le_sub_iff_add_le, le_div_iff₀ hPr] at hl
    nlinarith
  -- upper bound for an arc inside the box
  have h2 : ∀ b' : ℝ, ((((Finset.Icc 1 P).filter
      (fun p : ℕ => ∀ k : Fin 1, dZ ((p : ℝ) * v i) ≤ Δ / 2)).filter
        (fun p : ℕ => Int.fract ((p : ℝ) * v g - b') < Δ)).card : ℝ) ≤ 3 * Δ ^ 2 * P := by
    intro b'
    have hc := cnt (-Δ) b' (2 * Δ) Δ (by linarith) (by linarith) hΔ0.le (by linarith)
    have hsub : (((Finset.Icc 1 P).filter
        (fun p : ℕ => ∀ k : Fin 1, dZ ((p : ℝ) * v i) ≤ Δ / 2)).filter
          (fun p : ℕ => Int.fract ((p : ℝ) * v g - b') < Δ)) ⊆
        (Finset.Icc 1 P).filter (fun p : ℕ =>
          Int.fract ((p : ℝ) * v i - -Δ) < 2 * Δ ∧ Int.fract ((p : ℝ) * v g - b') < Δ) := by
      intro p hp
      obtain ⟨hp0, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp3⟩ := Finset.mem_filter.1 hp0
      exact Finset.mem_filter.2 ⟨hp1, costc_fract_of_dZ hΔ0 (by linarith) (hp3 0), hp2⟩
    have hcard := Nat.cast_le (α := ℝ) |>.2 (Finset.card_le_card hsub)
    have hu := (abs_le.1 hc).2
    rw [sub_le_iff_le_add, div_le_iff₀ hPr] at hu
    nlinarith
  have hlaw := costc_dirLaw_of_counts hP0 (fun _ : Fin 1 => v i) (v g) Δ (Δ / 2) (3 * Δ ^ 2)
    (by positivity) h1 h2
  have e : 3 * Δ ^ 2 / (Δ / 2) = 6 * Δ := by field_simp; ring
  rwa [e] at hlaw

/-- Paper: c:ostrowski-directions, the slope `w = L_{h_r} v_i`, `100 ≤ r ≤ H`. -/
theorem costc_case_high (hQ : 100 * ((A : ℝ) + 1) ≤ Q) (hσ1 : Q ^ (-(1 / 10) : ℝ) ≤ σ)
    (hσ2 : σ ≤ 1) (ht : DirTests a Q H v g) (r : ℕ) (hr : 100 ≤ r) (hrH : r ≤ H) (i : ι) :
    DirLaw (costcP Q) (costcL a (costcFirst a (Q ^ r)) (v i)) (v g) (σ / Q) (10 * (σ / Q)) := by
  obtain ⟨hΔ0, _, hΔ100, _, _, _, hN3⟩ := costc_dir_num hQ hσ1 hσ2
  set Δ := σ / Q with hΔ
  set h := costcFirst a (Q ^ r) with hh
  have hA : (1 : ℝ) ≤ (A : ℝ) + 1 := by linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)]
  have hQone : 1 ≤ Q := by nlinarith
  set P := costcP Q with hPdef
  have hP := costcP_ge (Q := Q)
  have hP0 := costcP_pos hQone
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP0
  have hε : 118 * Q ^ (-(30 / 2) : ℝ) ≤ Δ ^ 3 / 100 := by linarith
  have hΔ3 : Δ ^ 3 ≤ Δ ^ 2 := pow_le_pow_of_le_one hΔ0.le (by linarith) (by norm_num)
  have hres : ∀ k₀ k₁ k₂ : ℤ, (k₀ ≠ 0 ∨ k₁ ≠ 0 ∨ k₂ ≠ 0) → |(k₀ : ℝ)| ≤ Q ^ (30 : ℝ) →
      |(k₁ : ℝ)| ≤ Q ^ (30 : ℝ) → |(k₂ : ℝ)| ≤ Q ^ (30 : ℝ) →
      Q ^ (-3000 : ℝ) ≤ dZ (k₀ * (v i * qPrev a h) + k₁ * (v i * q a h) + k₂ * v g) := by
    intro k₀ k₁ k₂ hk h0 h1 h2
    by_cases hk01 : k₀ = 0 ∧ k₁ = 0
    · have hk₂ : k₂ ≠ 0 := by tauto
      have h2' : |(k₂ : ℝ)| ≤ Q ^ (600 : ℝ) :=
        h2.trans (Real.rpow_le_rpow_of_exponent_le hQone (by norm_num))
      have := ht.1 g k₂ hk₂ h2'
      simpa [hk01.1, hk01.2, costc_distZ_eq] using this
    · set k : Fin 2 → ℤ := ![k₀, k₁] with hk
      have hk0 : k ≠ 0 := by
        intro h0; apply hk01
        exact ⟨by simpa [hk] using congrFun h0 0, by simpa [hk] using congrFun h0 1⟩
      have hkn : (‖k‖ : ℝ) ≤ Q ^ (30 : ℝ) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
        fin_cases j
        · simpa [hk, Int.norm_eq_abs] using h0
        · simpa [hk, Int.norm_eq_abs] using h1
      have := ht.2.2 r hr hrH i k k₂ hk0 hkn h2
      rw [cost_dot_l] at this
      have e : (((k 0 * qPrev a h + k 1 * q a h : ℤ) : ℝ)) * v i + k₂ * v g =
          k₀ * (v i * qPrev a h) + k₁ * (v i * q a h) + k₂ * v g := by
        simp [hk]; ring
      rwa [← hh, e] at this
  have cnt := costc_count3 hQone (a := 30) (bx := 7000) (by norm_num) (by norm_num) hP
    (v i * qPrev a h) (v i * q a h) (v g) hres
  have hw : ∀ (p : ℕ) (k : Fin 2), (p : ℝ) * costcL a h (v i) k =
      if k = 0 then (p : ℝ) * (v i * qPrev a h) else (p : ℝ) * (v i * q a h) := by
    intro p k; fin_cases k <;> simp [costcL, lvec]
  have h1 : Δ ^ 2 / 2 * P ≤ (((Finset.Icc 1 P).filter
      (fun p : ℕ => ∀ k, dZ ((p : ℝ) * costcL a h (v i) k) ≤ Δ / 2)).card : ℝ) := by
    have hc := cnt (-(Δ / 2)) (-(Δ / 2)) 0 Δ Δ 1 hΔ0.le (by linarith) hΔ0.le (by linarith)
      zero_le_one le_rfl
    have hsub : ((Finset.Icc 1 P).filter (fun p : ℕ =>
        Int.fract ((p : ℝ) * (v i * qPrev a h) - -(Δ / 2)) < Δ ∧
          Int.fract ((p : ℝ) * (v i * q a h) - -(Δ / 2)) < Δ ∧
            Int.fract ((p : ℝ) * v g - 0) < 1)) ⊆
        (Finset.Icc 1 P).filter
          (fun p : ℕ => ∀ k, dZ ((p : ℝ) * costcL a h (v i) k) ≤ Δ / 2) := by
      intro p hp
      obtain ⟨hp1, hp2, hp3, _⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_filter.2 ⟨hp1, fun k => ?_⟩
      rw [hw]
      split_ifs
      · exact costc_dZ_of_fract hp2
      · exact costc_dZ_of_fract hp3
    have hcard := Nat.cast_le (α := ℝ) |>.2 (Finset.card_le_card hsub)
    have hl := (abs_le.1 hc).1
    rw [mul_one, le_sub_iff_add_le, le_div_iff₀ hPr] at hl
    nlinarith
  have h2 : ∀ b' : ℝ, ((((Finset.Icc 1 P).filter
      (fun p : ℕ => ∀ k, dZ ((p : ℝ) * costcL a h (v i) k) ≤ Δ / 2)).filter
        (fun p : ℕ => Int.fract ((p : ℝ) * v g - b') < Δ)).card : ℝ) ≤ 5 * Δ ^ 3 * P := by
    intro b'
    have hc := cnt (-Δ) (-Δ) b' (2 * Δ) (2 * Δ) Δ (by linarith) (by linarith) (by linarith)
      (by linarith) hΔ0.le (by linarith)
    have hsub : (((Finset.Icc 1 P).filter
        (fun p : ℕ => ∀ k, dZ ((p : ℝ) * costcL a h (v i) k) ≤ Δ / 2)).filter
          (fun p : ℕ => Int.fract ((p : ℝ) * v g - b') < Δ)) ⊆
        (Finset.Icc 1 P).filter (fun p : ℕ =>
          Int.fract ((p : ℝ) * (v i * qPrev a h) - -Δ) < 2 * Δ ∧
            Int.fract ((p : ℝ) * (v i * q a h) - -Δ) < 2 * Δ ∧
              Int.fract ((p : ℝ) * v g - b') < Δ) := by
      intro p hp
      obtain ⟨hp0, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp3⟩ := Finset.mem_filter.1 hp0
      have e0 := hp3 0; have e1 := hp3 1
      rw [hw] at e0 e1
      simp only [if_true, one_ne_zero, if_false] at e0 e1
      exact Finset.mem_filter.2 ⟨hp1, costc_fract_of_dZ hΔ0 (by linarith) e0,
        costc_fract_of_dZ hΔ0 (by linarith) e1, hp2⟩
    have hcard := Nat.cast_le (α := ℝ) |>.2 (Finset.card_le_card hsub)
    have hu := (abs_le.1 hc).2
    rw [sub_le_iff_le_add, div_le_iff₀ hPr] at hu
    nlinarith
  have hlaw := costc_dirLaw_of_counts hP0 (costcL a h (v i)) (v g) Δ (Δ ^ 2 / 2) (5 * Δ ^ 3)
    (by positivity) h1 h2
  have e : 5 * Δ ^ 3 / (Δ ^ 2 / 2) = 10 * Δ := by field_simp; ring
  rwa [e] at hlaw

end

end GelfondSarnak.PisotNumeration.COst
