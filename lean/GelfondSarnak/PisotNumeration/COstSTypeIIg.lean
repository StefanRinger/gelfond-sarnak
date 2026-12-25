import GelfondSarnak.PisotNumeration.COstSTypeIIe

/-!
# Ostrowski sampling: the averaged grid-bad error of Type II

Paper, proof of Proposition `c:ostrowski-sampling`, Type II: the grid-bad points of the
pairs `(m₁, m₂) ∈ [M, 2M)²` are grid-bad points `w = m_i y ∈ [MY, 4MY)` of the single copy
(`costs_gridBad_pair`); summing over the pairs costs a factor `2M` (`csmp4_pair_sum`), the
representations `w = m y` cost the divisor bound (`csmp4_pairs_GB`), and the single copy on
`[MY, 4MY)` is counted by `costs_gridbad_card`. The result is `≪ M² Y^{-ζε}`
(`costs_gbII_sum`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper: c:ostrowski-sampling, Type II: the averaged grid-bad error. -/
theorem costs_gbII_sum (hb : Bounded a A) (P : Polynomial ℚ) (hPI : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (jstar : Fin S.card)
    {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (b : ℕ → ℕ)
    {bexp ζ ε κ L₀ Cdiv x₀ Ca : ℝ} (hb0 : 0 < bexp) (hb4 : bexp ≤ 1 / 4) (hζ0 : 0 < ζ)
    (hζ1 : ζ ≤ 1 / 200) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100000)
    (hgb : ∀ (ε N : ℝ), (A : ℝ) + 1 < costlQ ε N → 4 ≤ costlH ε →
      ∀ {sh : COstLShape} (pp : COstSPoly sh), sh.s = P.natDegree → ∀ (Jt R : ℕ), 16 ≤ R →
      (R : ℝ) ≤ 2 * costlQ ε N ^ (5 : ℕ) → ∀ L : ℕ, L₀ ≤ L → ∀ A₀ : ℤ,
      (∀ i j (z : ℤ), A₀ ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z) →
      ∀ Λ : ℝ, (∀ i, |(pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| ≤ Λ) →
      (R : ℝ) * Λ ≤ 4 * costlQ ε N ^ (costlH ε + 1) * (L : ℝ) ^ (-(bexp * ζ / 4)) →
      ((A : ℝ) + 1) ^ 2 * costlQ ε N ^ Jt * R * pp.Bp ≤
        (L : ℝ) ^ ((P.natDegree : ℝ) - bexp * ζ / 4) →
      (((range L).filter (fun n : ℕ => costsGridBad a pp ε N R Jt (A₀ + n))).card : ℝ) ≤
        (sh.ng * sh.nS * costlUpperCount sh ε : ℕ) *
          (costsCA A * (((A : ℝ) + 1) * costlQ ε N) * (L / R + R * (L : ℝ) ^ (1 - κ))))
    (h8 : 8 * (ζ * ε) ≤ min κ (1 / 2)) (hCdiv0 : 0 ≤ Cdiv)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ (bexp * (ζ * ε)))
    (hR0 : ∀ x : ℝ, x₀ ≤ x → 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hCa : |(csmp4A P P.natDegree : ℝ)| ≤ Ca)
    (M Yn : ℕ) (hM : 1 ≤ M) (hY1 : 1 ≤ (Yn : ℝ))
    (hΛ : (M : ℝ) * Yn ≤ 2 * (2 * (Yn : ℝ)) ^ (1 / bexp))
    (hXL : ((M : ℝ) * Yn) ^ P.natDegree ≤ (Yn : ℝ) ^ (ζ * Lstar))
    (eQ : (A : ℝ) + 2 ≤ (Yn : ℝ) ^ (ζ * ε)) (eL₀ : L₀ ≤ Yn) (ex₀ : x₀ ≤ Yn)
    (eup : 6 * Ca * (Yn : ℝ) ^ (ζ * ε * 5) ≤ (Yn : ℝ) ^ (3 * ζ / 4))
    (elow : 8 * ((A : ℝ) + 1) ^ 2 * csmp4Bp P * (Yn : ℝ) ^ (ζ * ε * 5 + ζ / 4) ≤
      (Yn : ℝ) ^ (1 / 100 : ℝ)) :
    2 * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
        (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          costsGBw a P hP1 hlead S jstar υ Lstar hυ hL b ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊ (costsJt2 ε ζ Lstar P.natDegree M Yn)
            ((m₁ * y : ℕ) : ℤ) ∨
          costsGBw a P hP1 hlead S jstar υ Lstar hυ hL b ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊ (costsJt2 ε ζ Lstar P.natDegree M Yn)
            ((m₂ * y : ℕ) : ℤ))).card : ℝ)) / Yn ≤
      576 * ((1 * S.card * (costlM Lstar ε - costlH ε) : ℕ) : ℝ) *
        (costsCA A * ((A : ℝ) + 1)) * Cdiv * (M : ℝ) ^ 2 * (Yn : ℝ) ^ (-(ζ * ε)) := by
  -- notation
  set s := P.natDegree with hs_def
  set Y : ℝ := (Yn : ℝ) with hYdef
  set N : ℝ := Y ^ ζ with hN_def
  set Q : ℝ := costlQ ε N with hQ_def
  set H := costlH ε with hH_def
  set Mu := costlM Lstar ε with hMu_def
  set R := ⌈Q ^ (5 : ℕ)⌉₊ with hR_def
  set Jt := costsJt2 ε ζ Lstar s M Yn with hJt_def
  set pp := costsPP1 P hP1 hlead S jstar υ Lstar hυ hL b with hpp
  set GBn : ℤ → Prop := fun w =>
    costsGBw a P hP1 hlead S jstar υ Lstar hυ hL b ε N R Jt w with hGBn
  set Λ : ℝ := (M : ℝ) * Y with hΛdef
  -- basic facts
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hY0 : 0 < Y := by linarith only [hY1]
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hYΛ : Y ≤ Λ := by rw [hΛdef]; nlinarith
  have hQY : Q = Y ^ (ζ * ε) := by rw [hQ_def, costlQ, hN_def, ← Real.rpow_mul hY0.le]
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hQA : (A : ℝ) + 1 < Q := by rw [hQY]; linarith only [eQ]
  have hQ2 : 2 ≤ Q := by rw [hQY]; linarith only [eQ, hA0]
  have hQ1 : 1 < Q := by linarith only [hQ2]
  have hH1ε : 1 / ε ≤ H := Nat.le_ceil _
  have hH4 : 4 ≤ H := by
    have : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith only [hε1]
    exact_mod_cast this.trans hH1ε
  have hεH : ε * H ≤ 2 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ε by positivity)
    have : ε * H < ε * (1 / ε + 1) := mul_lt_mul_of_pos_left h hε
    rw [mul_add, mul_one_div_cancel hε.ne', mul_one] at this
    linarith only [this, hε1]
  have hεH1 : 1 ≤ ε * H := by
    have := (div_le_iff₀ hε).mp hH1ε; linarith only [this]
  have hHM : H ≤ Mu := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith only [hL]) hε.le)
  have hεM : Lstar ≤ ε * Mu := by
    have h := Nat.le_ceil (Lstar / ε)
    have : ε * (Lstar / ε) ≤ ε * Mu := mul_le_mul_of_nonneg_left h hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hYp : ∀ p q : ℝ, p ≤ q → Y ^ p ≤ Y ^ q := fun p q h => costs_rpow_le hY1 h
  have hQn : ∀ n : ℕ, Q ^ n = Y ^ (ζ * ε * n) := fun n => by
    rw [hQY, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
  -- the window `J_t`
  have hHUC : H + (Mu - H) = Mu := by omega
  set Tstar : ℝ := Λ ^ s * Y ^ (-(1 / 100 : ℝ)) with hTstar
  have hYs : Y ^ (s : ℝ) ≤ Λ ^ s := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hY0.le hYΛ s
  have hYm : Y ^ (-(1 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
  have hTlo : Y ^ ((s : ℝ) + -(1 / 100)) ≤ Tstar := by
    rw [Real.rpow_add hY0]
    exact mul_le_mul_of_nonneg_right hYs (by positivity)
  have hThi : Tstar ≤ Y ^ (ζ * Lstar) := by
    have : Tstar ≤ Λ ^ s := by
      rw [hTstar]
      calc Λ ^ s * Y ^ (-(1 / 100 : ℝ)) ≤ Λ ^ s * 1 :=
            mul_le_mul_of_nonneg_left hYm (by positivity)
        _ = Λ ^ s := mul_one _
    exact this.trans hXL
  have hJspec := costs_Jt_spec (ε := ε) (N := N) (Tstar := Tstar) (H := H) (M := H + (Mu - H))
    hQ1.le (by
      rw [hQn]
      refine le_trans (hYp _ _ ?_) hTlo
      have : ζ * ε * H ≤ 2 * ζ := by nlinarith
      linarith only [this, hζ1, hs1])
    (Nat.le_add_right _ _) (by
      rw [hHUC, hQn]
      refine hThi.trans (hYp _ _ ?_)
      have := mul_le_mul_of_nonneg_left hεM hζ0.le; linarith only [this])
  obtain ⟨-, -, hQJ, -⟩ := hJspec
  have hQJ' : Q ^ Jt ≤ Tstar := hQJ
  -- the denominator `R`
  have hQ5 : (32 : ℝ) ≤ Q ^ (5 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 5
    norm_num at this; linarith only [this]
  have hR5 : Q ^ (5 : ℕ) ≤ (R : ℝ) := Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ 2 * Q ^ (5 : ℕ) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Q ^ (5 : ℕ) by positivity)
    linarith only [this, hQ5]
  have hR16 : 16 ≤ R := by
    have : (16 : ℝ) ≤ R := by linarith only [hR5, hQ5]
    exact_mod_cast this
  -- the grid count of the single copy on `[MY, 4MY)`
  have hL3 : (((3 * M * Yn : ℕ) : ℝ)) = 3 * Λ := by rw [hΛdef, hYdef]; push_cast; ring
  have hL₀ : L₀ ≤ ((3 * M * Yn : ℕ) : ℝ) := by rw [hL3]; linarith only [eL₀, hYΛ, hY0]
  have hVN : ∀ i j (z : ℤ), ((M * Yn : ℕ) : ℤ) ≤ z →
      ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z := by
    intro i j z hz
    have hzr : Y ≤ (z : ℝ) := by
      have h1 : (((M * Yn : ℕ) : ℤ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have h2 : (((M * Yn : ℕ) : ℤ) : ℝ) = Λ := by rw [hΛdef, hYdef]; push_cast; ring
      linarith only [h1, h2, hYΛ]
    have hz0 : (0 : ℤ) ≤ z := le_trans (Int.natCast_nonneg _) hz
    have hmm : pp.mm i = 1 := rfl
    have hj0 : (0 : ℝ) ≤ (pp.jj j : ℝ) := Nat.cast_nonneg _
    refine (costs_VN_spec pp rfl rfl rfl hPI hR0 i j z (by rw [hmm]; positivity) ?_).2.1
    rw [hmm, Int.cast_one, one_mul]
    linarith only [ex₀, hzr, hj0]
  have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans hCa
  have hB1 : (1 : ℝ) ≤ csmp4Bp P := by exact_mod_cast csmp4Bp_pos P
  have hΛc : ∀ i, |(pp.cf (costsShape s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 20 hυ hL).s :
      ℝ) / pp.Bp * (pp.mm i : ℝ) ^ (costsShape s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 20
        hυ hL).s| ≤ Ca := by
    intro i
    show |((csmp4A P s : ℤ) : ℝ) / (csmp4Bp P : ℝ) * (((1 : ℤ) : ℝ)) ^ s| ≤ _
    rw [Int.cast_one, one_pow, mul_one, abs_div, Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hB1).trans hCa
  have hζ1' : ζ ≤ 1 := by linarith only [hζ1]
  have hup := costs_hupII (H := H) (L₁ := ((3 * M * Yn : ℕ) : ℝ)) hY1 (by rw [hL3]; linarith only [hYΛ, hY0])
    (by rw [hL3]; linarith only [hΛ]) hb0 hb4 hζ0 hζ1' hε hεH1 (R := (R : ℝ))
    (by rw [← hQY]; exact hR2) hCa0 eup
  rw [← hQY] at hup
  have hlow := costs_hlowII (L₁ := ((3 * M * Yn : ℕ) : ℝ)) (Ap := ((A : ℝ) + 1) ^ 2)
    (Bp := (csmp4Bp P : ℝ)) hY1 hYΛ hΛ hL3 hb0 hb4 hζ0 hζ1' hP1 (by rw [← hQY]; exact hR2)
    (Nat.cast_nonneg R) (by positivity) hQJ' hTstar (by positivity) (by positivity) elow
  have hlow' : ((A : ℝ) + 1) ^ 2 * Q ^ Jt * R * pp.Bp ≤
      ((3 * M * Yn : ℕ) : ℝ) ^ ((s : ℝ) - bexp * ζ / 4) := hlow
  have hGB := hgb ε N hQA hH4 pp rfl Jt R hR16 hR2 (3 * M * Yn) hL₀ ((M * Yn : ℕ) : ℤ) hVN Ca
    hΛc hup hlow'
  set GBc : ℝ := (((range (3 * M * Yn)).filter (fun n : ℕ =>
    GBn (((M * Yn : ℕ) : ℤ) + n))).card : ℝ) with hGBc_def
  have hCA : 0 ≤ costsCA A := by unfold costsCA; positivity
  have hGBc : GBc ≤ ((1 * S.card * (Mu - H) : ℕ) : ℝ) *
      (costsCA A * ((A : ℝ) + 1) * Y ^ (ζ * ε) * (3 * Λ / R + R * (3 * Λ) ^ (1 - κ))) := by
    refine le_trans hGB (le_of_eq ?_)
    show ((1 * S.card * (Mu - H) : ℕ) : ℝ) *
      (costsCA A * (((A : ℝ) + 1) * Q) * (((3 * M * Yn : ℕ) : ℝ) / R +
        R * ((3 * M * Yn : ℕ) : ℝ) ^ (1 - κ))) = _
    rw [hL3, hQY]
    ring
  -- the divisor bound
  have hξ : 0 < bexp * (ζ * ε) := by positivity
  have hYn1 : 1 ≤ Yn := by
    have : (1 : ℝ) ≤ (Yn : ℝ) := hY1
    exact_mod_cast this
  have hpairs := csmp4_pairs_GB (fun x : ℝ => GBn ⌊x⌋) M Yn hM hYn1 hξ hCdiv
  have hfl1 : ∀ m y : ℕ, (⌊(m : ℝ) * (y : ℝ)⌋ : ℤ) = ((m * y : ℕ) : ℤ) := fun m y => by
    rw [← Nat.cast_mul, Int.floor_natCast]
  have hfl2 : ∀ n : ℕ, (⌊((M * Yn + n : ℕ) : ℝ)⌋ : ℤ) = ((M * Yn : ℕ) : ℤ) + n := fun n => by
    rw [Int.floor_natCast]; push_cast; ring
  simp only [hfl1, hfl2] at hpairs
  have h4 : ((4 * M * Yn : ℕ) : ℝ) = 4 * Λ := by rw [hΛdef, hYdef]; push_cast; ring
  rw [h4] at hpairs
  -- the pairs
  have hps := csmp4_pair_sum (fun m y => GBn ((m * y : ℕ) : ℤ)) (Ico M (2 * M))
    (Ico Yn (2 * Yn))
  have hIc : (Ico M (2 * M)).card = M := by rw [Nat.card_Ico]; omega
  rw [hIc] at hps
  have hc1 : ζ * ε ≤ 1 := by nlinarith
  refine costs_gbII_err hY1 hYΛ hΛ rfl hb0 hb4 (by positivity) hc1
    (by rw [← hQY]; exact hR5) (by rw [← hQY]; exact hR2) (min_le_left κ (1 / 2))
    (le_trans (by positivity) h8) ((min_le_right κ (1 / 2)).trans (by norm_num)) h8
    (Nat.cast_nonneg _) (by positivity) hCdiv0 hGBc ?_
  refine hps.trans ?_
  exact mul_le_mul_of_nonneg_left hpairs (by positivity)


end GelfondSarnak.PisotNumeration.COst
