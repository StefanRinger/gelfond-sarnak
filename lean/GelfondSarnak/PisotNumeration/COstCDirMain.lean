import GelfondSarnak.PisotNumeration.COstCDirT

/-!
# Lemma c:ostrowski-directions (Ostrowski lower directions)

Paper, Appendix `pisot.tex`, Lemma `c:ostrowski-directions`. Assembly of
* the discarded slopes: `costc_case_indep` (`w = v_i`, `i ≠ g`), `costc_case_high`
  (`w = L_{h_r} v_i`, `r ≥ 100`), `costc_case_low` (`w = L_{h_r} v_i`, `2 ≤ r ≤ 99`);
* the uniform `t ∈ [T]`: `costc_T_disc`, `costc_T_high`, `costc_T_low`;
for `Q ≥ 100(A+1)`; for smaller `Q` the assertions hold with a constant depending on `A`
(the point mass at `p = 1`, and the trivial bounds).
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

noncomputable section

/-- The point mass at `p = 1` is a direction law with bound `1`. -/
theorem costc_dirLaw_trivial {κ : Type} {P : ℕ} (hP : 1 ≤ P) (w : κ → ℝ) (v₀ Δ : ℝ)
    (hΔ : 0 ≤ Δ) : DirLaw P w v₀ Δ 1 := by
  refine ⟨{1}, Finset.singleton_nonempty _, by simpa using hP, ?_, ?_⟩
  · intro p hp p' hp' k
    rw [Finset.mem_singleton] at hp hp'
    subst hp; subst hp'
    simp only [sub_self, zero_mul, costc_distZ_eq]
    simpa using (show dZ ((0 : ℤ) : ℝ) ≤ Δ by rw [dZ_intCast]; exact hΔ)
  · intro b
    unfold pairProb
    rw [Finset.card_singleton, Nat.cast_one, one_pow, div_one]
    have : ((({1} : Finset ℕ) ×ˢ ({1} : Finset ℕ)).filter (fun pp : ℕ × ℕ =>
        Int.fract (((pp.1 : ℝ) - pp.2) * v₀ - b) < Δ)).card ≤ 1 := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp
    exact_mod_cast this

/-- Paper: c:ostrowski-directions (Ostrowski lower directions). -/
theorem costc_directions : COstDirectionsStmt := by
  intro A
  set Q₀ : ℝ := 100 * ((A : ℝ) + 1) with hQ₀
  have hA : (1 : ℝ) ≤ (A : ℝ) + 1 := by linarith [(A.cast_nonneg : (0 : ℝ) ≤ A)]
  have hQ₀1 : 1 ≤ Q₀ := by rw [hQ₀]; linarith
  have hQ₀4 : 1 ≤ Q₀ ^ 4 := one_le_pow₀ hQ₀1
  have hAQ : (A : ℝ) + 1 ≤ Q₀ ^ 4 := by
    calc (A : ℝ) + 1 ≤ Q₀ := by rw [hQ₀]; linarith
      _ ≤ Q₀ ^ 4 := by
        calc Q₀ = Q₀ ^ 1 := (pow_one _).symm
          _ ≤ Q₀ ^ 4 := pow_le_pow_right₀ hQ₀1 (by norm_num)
  set C : ℝ := 2000 * Q₀ ^ 4 with hC
  refine ⟨C, by positivity, ?_⟩
  intro a hb Q hQ H ι v g ht
  have hQ0 : 0 < Q := by linarith
  -- `σ ≥ 1/Q`, so `Δ ≥ 1/Q²`
  have hσQ : ∀ σ : ℝ, Q ^ (-(1 / 10) : ℝ) ≤ σ → 1 / Q ≤ σ := by
    intro σ hσ
    refine le_trans ?_ hσ
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
  have hs2 : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → 1 ≤ σ ^ (-2 : ℤ) := by
    intro σ h0 h1
    rw [zpow_neg, zpow_ofNat]
    exact one_le_inv_iff₀.2 ⟨by positivity, by nlinarith⟩
  have hPpos : 1 ≤ costcP Q := costcP_pos hQ
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ1 hσ2
    have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) (hσQ σ hσ1)
    have hΔ0 : 0 < σ / Q := by positivity
    have hs := hs2 σ hσ0 hσ2
    -- a law with bound `K Δ`, `K ≤ C σ^{-2}`
    have hmono : ∀ K : ℝ, K ≤ C → K * (σ / Q) ≤ C * σ ^ (-2 : ℤ) * (σ / Q) := by
      intro K hK
      apply mul_le_mul_of_nonneg_right _ hΔ0.le
      have : C ≤ C * σ ^ (-2 : ℤ) := le_mul_of_one_le_right (by positivity) hs
      linarith
    by_cases hbig : Q₀ ≤ Q
    · refine ⟨fun i hig => costc_dirLaw_mono (costc_case_indep hbig hσ1 hσ2 ht i hig)
        (hmono 6 (by rw [hC]; nlinarith)), fun r hr2 hrH i => ?_⟩
      by_cases hr : 100 ≤ r
      · exact costc_dirLaw_mono (costc_case_high hbig hσ1 hσ2 ht r hr hrH i)
          (hmono 10 (by rw [hC]; nlinarith))
      · refine costc_dirLaw_mono (costc_case_low hb hbig hσ1 hσ2 ht r hr2 (by omega) i) ?_
        rw [hC]
        have : 2000 * ((A : ℝ) + 1) ≤ 2000 * Q₀ ^ 4 := by linarith
        have h1 : 0 < σ ^ (-2 : ℤ) * (σ / Q) := by positivity
        have := mul_le_mul_of_nonneg_right this h1.le
        simpa only [mul_assoc] using this
    · push Not at hbig
      have h1 : 1 ≤ C * σ ^ (-2 : ℤ) * (σ / Q) := by
        have e : C * σ ^ (-2 : ℤ) * (σ / Q) = C / (σ * Q) := by
          rw [zpow_neg, zpow_ofNat]; field_simp
        rw [e, le_div_iff₀ (by positivity), one_mul]
        have : σ * Q ≤ Q := by nlinarith
        rw [hC]; nlinarith
      exact ⟨fun i _ => costc_dirLaw_mono (costc_dirLaw_trivial hPpos _ _ _ hΔ0.le) h1,
        fun r _ _ i => costc_dirLaw_mono (costc_dirLaw_trivial hPpos _ _ _ hΔ0.le) h1⟩
  · intro i b ℓ hℓ0 hℓ1
    refine (costc_T_disc hQ ht i b ℓ hℓ0 hℓ1).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hC]; nlinarith
  · intro r hr2 hrH i σ hσ1 hσ2 u hu1 hu2 y
    have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) (hσQ σ hσ1)
    have hΔ0 : 0 < σ / Q := by positivity
    by_cases hbig : Q₀ ≤ Q
    · by_cases hr : 100 ≤ r
      · refine (costc_T_high hbig hσ1 hσ2 ht r hr hrH i u hu1 hu2 y).trans ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hC]; nlinarith
      · refine (costc_T_low hb hbig hσ1 hσ2 ht r hr2 (by omega) i u hu1 hu2 y).trans ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hC]; nlinarith
    · push Not at hbig
      have hT0 : (0 : ℝ) < costcT Q := by exact_mod_cast costcT_pos hQ
      have hle1 : (((Finset.Icc 1 (costcT Q)).filter (fun t : ℕ => ∀ k : Fin 2,
          Int.fract ((t : ℝ) * costcL a (costcFirst a (Q ^ r)) (v i) k - y k) < u)).card : ℝ) /
            costcT Q ≤ 1 := by
        rw [div_le_one hT0]
        have := Finset.card_filter_le (Finset.Icc 1 (costcT Q)) (fun t : ℕ => ∀ k : Fin 2,
          Int.fract ((t : ℝ) * costcL a (costcFirst a (Q ^ r)) (v i) k - y k) < u)
        rw [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast this
      refine hle1.trans ?_
      have hΔ : 1 / Q ^ 2 ≤ σ / Q := by
        rw [div_le_div_iff₀ (by positivity) hQ0]
        have := hσQ σ hσ1
        rw [div_le_iff₀ hQ0] at this
        nlinarith
      have hQ4 : Q ^ 4 ≤ Q₀ ^ 4 := pow_le_pow_left₀ hQ0.le hbig.le 4
      have hΔ2 : 1 / Q ^ 4 ≤ (σ / Q) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hΔ 2
        rw [div_pow, one_pow, ← pow_mul] at this
        exact this
      have h1 : 1 ≤ Q ^ 4 * (σ / Q) ^ 2 := by
        rw [div_le_iff₀ (by positivity)] at hΔ2; linarith
      have h2 : Q ^ 4 * (σ / Q) ^ 2 ≤ Q₀ ^ 4 * (σ / Q) ^ 2 :=
        mul_le_mul_of_nonneg_right hQ4 (by positivity)
      rw [hC]; nlinarith

end

end GelfondSarnak.PisotNumeration.COst
