import GelfondSarnak.PisotNumeration.COstSBoxRep
import GelfondSarnak.PisotNumeration.COstSCount

/-!
# Ostrowski sampling: the deleted points of one box

Paper, proof of Proposition `c:ostrowski-sampling`: the grid-bad points (some used upper
coordinate `R_ij(y) b_{h_r}` within `Q^{-5}` of a frontier) and the changes of the high words
under the translations.

* `costs_gridbad_card`: the grid-bad points of a box, summed over the copies and the upper
  windows, by `costs_copy_count`;
* `costs_termchange_card`: the points of a box with a high-word change within `Z`, by
  `costs_high_count`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset Polynomial

variable {a : ℕ → ℕ} {A : ℕ}

/-- `R_ij(z) = V_ij(z)` for the polynomial `V_ij = P(m_i X + j) + b_j`. -/
theorem costs_VR_eval {sh : COstLShape} (pp : COstSPoly sh) (i : Fin sh.ng) (j : Fin sh.nS)
    (z : ℝ) : costsVR pp i j z =
      (csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) 0).eval z := by
  rw [csmp2PolyX_eval]; unfold costsVR; push_cast; ring_nf

theorem costs_lead_ge {sh : COstLShape} (pp : COstSPoly sh) (i : Fin sh.ng) :
    1 / (pp.Bp : ℝ) ≤ |(pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| := by
  have hB : (0 : ℝ) < pp.Bp := by exact_mod_cast Nat.pos_of_ne_zero pp.Bp_pos
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have h1 : (1 : ℝ) ≤ |(pp.cf sh.s : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs pp.lead_ne
  have h2 : (1 : ℝ) ≤ |(pp.mm i : ℝ)| ^ sh.s := by
    refine one_le_pow₀ ?_
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (pp.mm_ne i)
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hB]
  nlinarith

open Classical in
/-- Paper: c:ostrowski-sampling, the grid-bad points of a box. -/
theorem costs_gridbad_card (hb : Bounded a A) {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ ∀ (ε N : ℝ), (A : ℝ) + 1 < costlQ ε N → 4 ≤ costlH ε →
      ∀ {sh : COstLShape} (pp : COstSPoly sh), sh.s = s → ∀ (Jt R : ℕ), 16 ≤ R →
      (R : ℝ) ≤ 2 * costlQ ε N ^ (5 : ℕ) → ∀ L : ℕ, L₀ ≤ L → ∀ A₀ : ℤ,
      (∀ i j (z : ℤ), A₀ ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z) →
      ∀ Λ : ℝ, (∀ i, |(pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| ≤ Λ) →
      (R : ℝ) * Λ ≤ 4 * costlQ ε N ^ (costlH ε + 1) * (L : ℝ) ^ (-η) →
      ((A : ℝ) + 1) ^ 2 * costlQ ε N ^ Jt * R * pp.Bp ≤ (L : ℝ) ^ ((s : ℝ) - η) →
      (((range L).filter (fun n : ℕ => costsGridBad a pp ε N R Jt (A₀ + n))).card : ℝ) ≤
        (sh.ng * sh.nS * costlUpperCount sh ε : ℕ) *
          (costsCA A * (((A : ℝ) + 1) * costlQ ε N) * (L / R + R * (L : ℝ) ^ (1 - κ))) := by
  obtain ⟨κ, L₀, hκ, hcc⟩ := costs_copy_count hb hs hη hη1
  refine ⟨κ, L₀, hκ, fun ε N hQ hH4 sh pp hss Jt R hR16 hR2 L hL A₀ hVN Λ hΛ hup hlow => ?_⟩
  set Q := costlQ ε N with hQd
  set H := costlH ε with hHd
  have hQ1 : 1 < Q := by have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
                         linarith
  set Bnd := costsCA A * (((A : ℝ) + 1) * Q) * (L / R + R * (L : ℝ) ^ (1 - κ)) with hBnd
  have hBnd0 : 0 ≤ Bnd := by
    have : 0 ≤ costsCA A := by unfold costsCA; positivity
    positivity
  set T : Fin sh.ng × Fin sh.nS × Fin (costlUpperCount sh ε) → Finset ℕ := fun c =>
    (range L).filter (fun n : ℕ => H + 1 + (c.2.2 : ℕ) ≤ Jt ∧
      ((costsVN pp c.1 c.2.1 (A₀ + n) : ℕ) : ℝ) • bvec a (costlh a ε N (H + 1 + c.2.2)) ∈
        costlNearB a (costlh a ε N (H + c.2.2)) (costlh a ε N (H + 1 + c.2.2)) (1 / R))
    with hT
  have hsub : (range L).filter (fun n : ℕ => costsGridBad a pp ε N R Jt (A₀ + n)) ⊆
      univ.biUnion T := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hnL, i, j, k, hk, hin⟩ := hn
    rw [mem_biUnion]
    exact ⟨(i, j, k), mem_univ _, mem_filter.mpr ⟨hnL, hk, hin⟩⟩
  have hTc : ∀ c, ((T c).card : ℝ) ≤ Bnd := by
    rintro ⟨i, j, k⟩
    by_cases hk : H + 1 + (k : ℕ) ≤ Jt
    · set V := csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) 0 with hV
      obtain ⟨hVd, hVl⟩ := csmp2PolyX_natDegree sh.s_pos pp.Bp_pos pp.lead_ne (pp.mm_ne i)
        (pp.jj j) (pp.bsh (pp.jj j)) 0
      have hcoeff : V.coeff s = (pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s := by
        rw [← hss, ← hVl, Polynomial.leadingCoeff, hVd]
      have hsub' : T (i, j, k) ⊆ (range L).filter (fun x : ℕ =>
          V.eval ((A₀ + (x : ℤ) : ℤ) : ℝ) • bvec a (costlh a ε N (H + 1 + k)) ∈
            costlNearB a (costlh a ε N (H + 1 + k - 1)) (costlh a ε N (H + 1 + k)) (1 / R)) := by
        intro n hn
        rw [hT, mem_filter] at hn
        rw [mem_filter]
        refine ⟨hn.1, ?_⟩
        rw [show H + 1 + (k : ℕ) - 1 = H + k by omega, ← costs_VR_eval,
          ← hVN i j _ (by omega)]
        exact hn.2.2
      have hQr1 : Q ^ (H + 1) ≤ Q ^ (H + 1 + (k : ℕ)) := pow_le_pow_right₀ hQ1.le (by omega)
      have hQrJ : Q ^ (H + 1 + (k : ℕ)) ≤ Q ^ Jt := pow_le_pow_right₀ hQ1.le hk
      have hB0 : (0 : ℝ) ≤ pp.Bp := Nat.cast_nonneg _
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hLη : (0 : ℝ) ≤ (L : ℝ) ^ (-η) := by positivity
      refine (Nat.cast_le.mpr (card_le_card hsub')).trans ?_
      refine hcc ε N hQ hH4 (H + 1 + k) (by omega) R hR16 hR2 L hL A₀ V (by rw [hVd, hss])
        pp.Bp (Λ := Λ) (Nat.pos_of_ne_zero pp.Bp_pos) (hcoeff ▸ costs_lead_ge pp i)
        (hcoeff ▸ hΛ i) (hup.trans (by gcongr)) (le_trans ?_ hlow)
      gcongr
    · have : T (i, j, k) = ∅ := by
        rw [hT]
        exact filter_eq_empty_iff.mpr fun n _ h => hk h.1
      rw [this, card_empty, Nat.cast_zero]
      exact hBnd0
  calc (((range L).filter (fun n : ℕ => costsGridBad a pp ε N R Jt (A₀ + n))).card : ℝ)
      ≤ ((univ.biUnion T).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ c, ((T c).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c : Fin sh.ng × Fin sh.nS × Fin (costlUpperCount sh ε), Bnd := sum_le_sum fun c _ => hTc c
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin, mul_assoc]

open Classical in
/-- Paper: c:ostrowski-sampling, the points of a box with a high-word change within `Z`. -/
theorem costs_termchange_card (hb : Bounded a A) {sh : COstLShape} (pp : COstSPoly sh)
    (A₀ : ℤ) (L Lp Z : ℕ) (hLp : 1 ≤ Lp)
    (hmono : ∀ i j, Monotone (fun n : ℕ => costsVN pp i j (A₀ + n))) (Dmax : ℕ)
    (hD : ∀ i j, costsVN pp i j (A₀ + ((L + Z : ℕ) : ℤ)) ≤ costsVN pp i j A₀ + Dmax) :
    (((range L).filter (fun n : ℕ => costsTermChange a pp Lp Z (A₀ + n))).card : ℝ) ≤
      (sh.ng * sh.nS : ℕ) * (Z * (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) + 1 : ℝ)) := by
  set T : Fin sh.ng × Fin sh.nS → Finset ℕ := fun c =>
    (range L).filter (fun n => ∃ w ≤ Z, ∃ i, Lp ≤ i ∧
      digit a i ((fun n : ℕ => costsVN pp c.1 c.2 (A₀ + n)) (n + w)) ≠
        digit a i ((fun n : ℕ => costsVN pp c.1 c.2 (A₀ + n)) n)) with hT
  have hsub : (range L).filter (fun n : ℕ => costsTermChange a pp Lp Z (A₀ + n)) ⊆
      univ.biUnion T := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hnL, i, j, w, hw, l, hl, hne⟩ := hn
    rw [mem_biUnion]
    refine ⟨(i, j), mem_univ _, mem_filter.mpr ⟨hnL, w, hw, l, hl, ?_⟩⟩
    simp only
    rwa [show A₀ + ((n + w : ℕ) : ℤ) = A₀ + n + w by push_cast; ring]
  have hTc : ∀ c, ((T c).card : ℝ) ≤ Z * (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) + 1 : ℝ) := by
    rintro ⟨i, j⟩
    set top := max (Lp + 1) (costsVN pp i j (A₀ + ((L + Z : ℕ) : ℤ)) + 1) with htop
    have htopq : (fun n : ℕ => costsVN pp i j (A₀ + n)) (L + Z) < q a top := by
      simp only
      calc costsVN pp i j (A₀ + ((L + Z : ℕ) : ℤ))
          < q a (costsVN pp i j (A₀ + ((L + Z : ℕ) : ℤ)) + 1) := cost_lt_q_succ hb _
        _ ≤ q a top := cost_q_mono hb (le_max_right _ _)
    have h := costs_high_count hb hLp (by omega : Lp < top) _ (hmono i j) L Z htopq
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : (costsVN pp i j (A₀ + ((L + Z : ℕ) : ℤ)) - costsVN pp i j (A₀ + ((0 : ℕ) : ℤ)) +
        q a Lp) / q a (Lp - 1) ≤ (Dmax + q a Lp) / q a (Lp - 1) :=
      Nat.div_le_div_right (by
        have := hD i j
        have e0 : A₀ + ((0 : ℕ) : ℤ) = A₀ := by simp
        rw [e0]; omega)
    exact_mod_cast Nat.add_le_add_right this 1
  calc (((range L).filter (fun n : ℕ => costsTermChange a pp Lp Z (A₀ + n))).card : ℝ)
      ≤ ((univ.biUnion T).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ c, ((T c).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c : Fin sh.ng × Fin sh.nS, (Z * (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) + 1 : ℝ)) :=
        sum_le_sum fun c _ => hTc c
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin]

end GelfondSarnak.PisotNumeration.COst
