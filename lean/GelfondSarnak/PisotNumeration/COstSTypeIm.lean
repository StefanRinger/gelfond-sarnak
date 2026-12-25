import GelfondSarnak.PisotNumeration.COstSTypeI

/-!
# Ostrowski sampling: the Type I statement

Paper, proof of Proposition `c:ostrowski-sampling`, Type I (`g = 1`, `1 ≤ m_1 ≤ X^{2b}`,
`Y = X/m_1 ≥ X^{1/2}`, `N = Y^{ζ_1}`): the eventual scale conditions (`costs_typeI_ev`), the
short intervals (`|J| ≤ Y^{1-c'} + 1`, empty data measure) and the long boxes
(`costs_typeI_long`), with error `O(Y^{-min(ζ_1 ε, c')})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration GelfondSarnak.Arithmetic Finset Filter

variable {a : ℕ → ℕ} {A : ℕ}

/-- The eventual scale conditions of a long Type I box. -/
theorem costs_typeI_ev {s : ℕ} (hs : 1 ≤ s) (A Bp : ℕ) (L₀ x₀ JS Ca : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100000) :
    ∃ Y₁ : ℝ, 1 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y →
      ((A : ℝ) + 2) * Y ^ (0 : ℝ) ≤ Y ^ (costsZeta1 s * ε) ∧
      L₀ * Y ^ (0 : ℝ) ≤ Y ^ (1 - costsCut s) ∧
      2 * (x₀ + JS + 2) * Y ^ (0 : ℝ) ≤ Y ^ (1 : ℝ) ∧
      Ca * Y ^ (costsZeta1 s * (5 * ε + 1 / 1000)) ≤ Y ^ (costsZeta1 s / 2) ∧
      2 * ((A : ℝ) + 1) ^ 2 * Bp * Y ^ (costsZeta1 s * (5 * ε + 1 / 1000) + s - 1 / 100) ≤
        Y ^ ((1 - costsCut s) * (s - costsZeta1 s / 2)) ∧
      (1 + (Bp : ℝ)) * Y ^ (2 * csmp3Tau s + 2 * costsZeta1 s) ≤ Y ^ (1 : ℝ) ∧
      2 * Y ^ (costsZeta1 s / 10) ≤ Y ^ costsZeta1 s := by
  have hζ0 := costsZeta1_pos s
  obtain ⟨hζKw, hζτ⟩ := costs_zeta_facts s
  have hτ1 := csmp3Tau_le hs
  have hKw0 : (0 : ℝ) ≤ costsKw s := Nat.cast_nonneg _
  have hζ6 : costsZeta1 s * 3 ≤ 1 / 200 := by nlinarith
  have hc1 := costsCut_le s
  have hc0 := costsCut_pos s
  have hcs := costs_cut_s s
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hζε : costsZeta1 s * ε ≤ costsZeta1 s * (1 / 100000) :=
    mul_le_mul_of_nonneg_left hε1 hζ0.le
  have hcζ : 0 ≤ costsCut s * costsZeta1 s := by positivity
  have e1 := csamp_ev_mul_le ((A : ℝ) + 2) (show (0 : ℝ) < costsZeta1 s * ε by positivity)
  have e2 := csamp_ev_mul_le L₀ (show (0 : ℝ) < 1 - costsCut s by linarith)
  have e3 := csamp_ev_mul_le (2 * (x₀ + JS + 2)) (show (0 : ℝ) < 1 by norm_num)
  have e4 := csamp_ev_mul_le Ca
    (show costsZeta1 s * (5 * ε + 1 / 1000) < costsZeta1 s / 2 by nlinarith)
  have e5 := csamp_ev_mul_le (2 * ((A : ℝ) + 1) ^ 2 * Bp)
    (show costsZeta1 s * (5 * ε + 1 / 1000) + s - 1 / 100 <
      (1 - costsCut s) * (s - costsZeta1 s / 2) by nlinarith)
  have e6 := csamp_ev_mul_le (1 + (Bp : ℝ))
    (show 2 * csmp3Tau s + 2 * costsZeta1 s < 1 by linarith)
  have e7 := csamp_ev_mul_le 2 (show costsZeta1 s / 10 < costsZeta1 s by linarith)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7))))))
  exact ⟨max Y₁ 1, le_max_right _ _, fun Y hY => hY₁ Y (le_trans (le_max_left _ _) hY)⟩

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:ostrowski-sampling, Type I (`g = 1`): for `1 ≤ m_1 ≤ X^{2b}` every summation
interval `J ⊆ [Y, 2Y)`, `Y = X/m_1`, admits the local representation of c:ostrowski-local at
`N = Y^{ζ_1}` with error `O(Y^{-c})`. -/
theorem costs_typeI (hb : Bounded a A) (P : Polynomial ℚ) (hPI : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty)
    (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) {bexp υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (hb4 : bexp ≤ 1 / 4)
    (hbζ : 4000 * (P.natDegree : ℝ) * bexp ≤ costsZeta1 P.natDegree)
    (hLs : 2 * (P.natDegree : ℝ) ≤ Lstar * costsZeta1 P.natDegree) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k → ∀ jstar : Fin S.card,
    ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      COstCharLocalRep a
        (costsShape P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 20 hυ hL)
        ε ((X / m₁) ^ costsZeta1 P.natDegree) k θ (ccharEnum S) (X / m₁)
        (fun y => costsF a P S b θ Q₀ (m₁ * y)) J.indices (Cerr * (X / m₁) ^ (-cerr)) := by
  have hζ0 : 0 < costsZeta1 P.natDegree := costsZeta1_pos _
  obtain ⟨-, hζτ⟩ := costs_zeta_facts P.natDegree
  have hτ1 := csmp3Tau_le hP1
  have hζ1 : costsZeta1 P.natDegree ≤ 1 := hζτ.trans (by linarith only [hτ1])
  -- polynomial data
  have hBp := csmp4Bp_pos P
  have has := csmp4_A_pos hlead
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, hx₀, hRmono⟩ := csmp4_polyR_mono hP1 hBp has
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le P.natDegree (csmp4A P) hBp
  set JS : ℝ := (S.max' hS : ℝ) + 1 with hJS_def
  have hJS1 : 1 ≤ JS := by have := Nat.cast_nonneg (α := ℝ) (S.max' hS); linarith only [this]
  have hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS := fun j => by
    have h1 := S.le_max' _ (csmp4_ccharEnum_mem S j)
    have : (ccharEnum S j : ℝ) ≤ (S.max' hS : ℝ) := by exact_mod_cast h1
    linarith only [this]
  -- the grid count
  obtain ⟨κ, L₀, hκ, hgb⟩ := costs_gridbad_card hb hP1 (η := costsZeta1 P.natDegree / 2)
    (by positivity) (by linarith only [hζ1])
  set κ' := min κ (1 / 2) with hκ'_def
  have hκ'0 : 0 < κ' := lt_min hκ (by norm_num)
  have hE0 : 0 < costsEps0 P.natDegree := lt_min (by norm_num) (costsEpsOff_pos hP1)
  refine ⟨min (costsEps0 P.natDegree) (κ' / (7 * costsZeta1 P.natDegree)),
    lt_min hE0 (by positivity), fun ε hε hεε₁ => ?_⟩
  rw [lt_min_iff] at hεε₁
  obtain ⟨hεE, hεκ⟩ := hεε₁
  have hε1 : ε ≤ 1 / 100000 := hεE.le.trans (min_le_left _ _)
  have h7 : 7 * (costsZeta1 P.natDegree * ε) ≤ κ' := by
    rw [lt_div_iff₀ (by positivity)] at hεκ; linarith only [hεκ]
  obtain ⟨C, Y₀b, hC, hY₀b, hbox⟩ := costs_typeI_box hb hP1 (csmp4Bp P) hBp (Ca := Ca) hJS1
    ε hε hεE.le (costsZeta1 P.natDegree) hζ0 le_rfl
  obtain ⟨Y₁, hY₁, hev⟩ := costs_typeI_ev hP1 A (csmp4Bp P) L₀ x₀ JS Ca hε hε1
  set ζ := costsZeta1 P.natDegree with hζ_def
  set c' := costsCut P.natDegree with hc'_def
  have hc'0 : 0 < c' := costsCut_pos _
  have hc'1 : c' ≤ 1 / 200 := costsCut_le _
  set cerr := min (ζ * ε) c' with hcerr_def
  have hcerr0 : 0 < cerr := lt_min (by positivity) hc'0
  set C0 := C + costsCGB A S.card (costlM Lstar ε - costlH ε) +
    costsCTC A S.card (csmp4Bp P) P.natDegree CR + 1 with hC0_def
  have hC0 : 0 ≤ C0 := by
    have h1 : 0 ≤ costsCGB A S.card (costlM Lstar ε - costlH ε) := by
      unfold costsCGB costsCA; positivity
    have h2 : 0 ≤ costsCTC A S.card (csmp4Bp P) P.natDegree CR := by
      unfold costsCTC; positivity
    linarith only [h1, h2, hC]
  set Y₀ := max Y₀b Y₁ with hY₀_def
  have hY₀1 : 1 ≤ Y₀ := le_trans hY₁ (le_max_right _ _)
  refine ⟨C0 + 2, cerr, Y₀ ^ 2, by linarith only [hC0], hcerr0, one_le_pow₀ hY₀1,
    fun X hX b θ Q₀ hQ₀ jstar m₁ hm₁ hm₁X J => ?_⟩
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hY₀1) hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
  suffices key : ∀ Y : ℝ, Y = X / m₁ → ∀ Jf : Finset ℕ, Set.OrdConnected (Jf : Set ℕ) →
      (∀ n ∈ Jf, Y ≤ n) → (∀ n ∈ Jf, (n : ℝ) < 2 * Y) →
      COstCharLocalRep a
        (costsShape P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 20 hυ hL)
        ε (Y ^ ζ) k θ (ccharEnum S) Y (fun y => costsF a P S b θ Q₀ (m₁ * y)) Jf
        ((C0 + 2) * Y ^ (-cerr)) by
    exact key _ rfl J.indices J.orderConnected J.lower J.upper
  intro Y hYdef Jf hJo hJl hJu
  have hm₁0 : (0 : ℝ) < m₁ := lt_of_lt_of_le one_pos hm₁r
  have hXY : X = m₁ * Y := by rw [hYdef]; field_simp
  have hYX12 : X ^ (1 / 2 : ℝ) ≤ Y := by
    have h1 : X / X ^ (2 * bexp) ≤ Y := by
      rw [hYdef]; exact div_le_div_of_nonneg_left hX0.le hm₁0 hm₁X
    have h2 : X / X ^ (2 * bexp) = X ^ (1 - 2 * bexp) := by
      rw [Real.rpow_sub hX0, Real.rpow_one]
    have h3 : X ^ (1 / 2 : ℝ) ≤ X ^ (1 - 2 * bexp) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hb4])
    rw [h2] at h1; exact h3.trans h1
  have hY₀Y : Y₀ ≤ Y := by
    refine le_trans ?_ hYX12
    refine csmp4_le_rpow_of (by linarith only [hY₀1]) (by norm_num) ?_
    rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hX
  have hY1 : 1 ≤ Y := le_trans hY₀1 hY₀Y
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hms : (m₁ : ℝ) ^ P.natDegree ≤ (Y ^ ζ) ^ (1 / 1000 : ℝ) := by
    have h1 : (m₁ : ℝ) ^ P.natDegree ≤ (X ^ (2 * bexp)) ^ P.natDegree :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm₁X _
    have h2 : (X ^ (2 * bexp)) ^ P.natDegree = X ^ (2 * bexp * P.natDegree) := by
      rw [← Real.rpow_mul_natCast hX0.le]
    have h3 : X ^ (2 * bexp * P.natDegree) ≤ X ^ ((1 / 2 : ℝ) * (ζ / 1000)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hbζ])
    have h4 : X ^ ((1 / 2 : ℝ) * (ζ / 1000)) = (X ^ (1 / 2 : ℝ)) ^ (ζ / 1000) :=
      Real.rpow_mul hX0.le _ _
    have h5 : (X ^ (1 / 2 : ℝ)) ^ (ζ / 1000) ≤ Y ^ (ζ / 1000) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hYX12 (by positivity)
    have h6 : (Y ^ ζ) ^ (1 / 1000 : ℝ) = Y ^ (ζ / 1000) := by
      rw [← Real.rpow_mul hY0.le]; ring_nf
    rw [h6]; rw [h2] at h1; rw [h4] at h3; exact h1.trans (h3.trans h5)
  have hYb : Y₀b ≤ Y := le_trans (le_max_left _ _) hY₀Y
  obtain ⟨eQ, eL₀, ex₀, eup, elow, eZ, eT⟩ := hev Y (le_trans (le_max_right _ _) hY₀Y)
  have hG : ∀ n, ‖(fun y => costsF a P S b θ Q₀ (m₁ * y)) n‖ ≤ 1 := fun n => by
    simp only [costsF]; rw [eR_eq_e, GelfondSarnak.norm_e]
  have hYc : ∀ x : ℝ, cerr ≤ x → Y ^ (-x) ≤ Y ^ (-cerr) := fun x hx =>
    csmp4_rpow_le_rpow_neg hY1 hx
  have hYpos : 0 ≤ Y ^ (-cerr) := Real.rpow_nonneg hY0.le _
  have hQpos : 0 < costlQ ε (Y ^ ζ) := by unfold costlQ; positivity
  have hshort : (Jf.card : ℝ) ≤ Y ^ (1 - c') + 1 →
      COstCharLocalRep a
        (costsShape P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 20 hυ hL)
        ε (Y ^ ζ) k θ (ccharEnum S) Y (fun y => costsF a P S b θ Q₀ (m₁ * y)) Jf
        ((C0 + 2) * Y ^ (-cerr)) := fun hcard => by
    refine costs_rep_mono (costs_rep_empty (costs_olh_empty _ ε (Y ^ ζ)
      (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
      (show (0 : ℝ) ≤ 20 by norm_num) hQpos) hY0 hG) ?_
    have e1 : (Y ^ (1 - c') + 1) / Y = Y ^ (-c') + 1 / Y := by
      rw [add_div, Real.rpow_sub hY0, Real.rpow_one, Real.rpow_neg hY0.le]
      field_simp
    have h1 : (Jf.card : ℝ) / Y ≤ (Y ^ (1 - c') + 1) / Y :=
      div_le_div_of_nonneg_right hcard hY0.le
    have h2 : Y ^ (-c') ≤ Y ^ (-cerr) := hYc _ (min_le_right _ _)
    have h3 : 1 / Y ≤ Y ^ (-cerr) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact hYc _ (le_trans (min_le_right _ _) (by linarith only [hc'1]))
    have h4 : 2 * Y ^ (-cerr) ≤ (C0 + 2) * Y ^ (-cerr) :=
      mul_le_mul_of_nonneg_right (by linarith only [hC0]) hYpos
    linarith only [e1, h1, h2, h3, h4]
  by_cases hne : Jf.Nonempty
  swap
  · apply hshort
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Y ^ (1 - c') := Real.rpow_nonneg hY0.le _
    linarith only [this]
  obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ := csmp4_Jbox Jf hJo hJl hJu hne
  by_cases hlong : Y ^ (1 - c') ≤ L
  swap
  · apply hshort
    have : (Jf.card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
    linarith only [this, not_le.mp hlong]
  have hrep := costs_typeI_long hb P hPI hP1 hlead S hS1 k hυ hL hLs b θ Q₀ hQ₀ jstar m₁ hm₁
    hε hεE.le hgb (min_le_left _ _) hκ'0 (min_le_right _ _) h7 hbox hC hCa hx₀ hRmono hCR0
    hCR hJS1 hjjJ hXY hY1 hms hYb eQ eL₀ ex₀ eup elow eZ eT Jf Anat L hAY hLY hAL hsub hdiff
    hlong
  refine costs_rep_mono hrep ?_
  have h1 : Y ^ (-(ζ * ε)) ≤ Y ^ (-cerr) := hYc _ (min_le_left _ _)
  have h2 : C0 * Y ^ (-(ζ * ε)) ≤ (C0 + 2) * Y ^ (-cerr) :=
    mul_le_mul (by linarith only) h1 (Real.rpow_nonneg hY0.le _) (by linarith only [hC0])
  exact h2

end GelfondSarnak.PisotNumeration.COst
