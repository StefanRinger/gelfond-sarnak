import GelfondSarnak.PisotNumeration.COstSPair

/-!
# Ostrowski sampling: one long box of a Type II pair

Paper, proof of Proposition `c:ostrowski-sampling`, Type II: for a retained pair
`(m₁, m₂) ∈ [M, 2M)²` and a box `[A₀, A₀ + L) ⊆ J ⊆ [Y, 2Y)` (missing at most one point of
`J`), the box data of `costs_typeII_box`, the grid readings of the upper windows `H < r ≤ J_t`
and the constant high words give the representation of
`Y^{-1} ∑_{y ∈ J} f(m₁ y) conj f(m₂ y)` with error
`C N^{-2} + 2 #{y ∈ [Y, 2Y) : m₁ y or m₂ y grid-bad}/Y + O(Y^{-ζε}) + 1/Y`
(`costs_typeII_long`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

open scoped ComplexConjugate

variable {a : ℕ → ℕ} {A : ℕ}

/-- The high-word constant of Type II. -/
def costsCTC2 (A nS Bp s : ℕ) (CR : ℝ) : ℝ :=
  (nS : ℝ) * (1 + Bp) * (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2)

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:ostrowski-sampling, Type II: one long box of a retained pair. -/
theorem costs_typeII_long (hb : Bounded a A) (P : Polynomial ℚ) (hPI : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (k : ℕ)
    {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) (jstar : Fin S.card) (M m₁ m₂ Yn : ℕ)
    (hM : 1 ≤ M) (hM₁ : M ≤ m₁) (hM₂ : M ≤ m₂) (hm₁ : m₁ < 2 * M) (hm₂ : m₂ < 2 * M)
    {ε ζ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100000) (hζ0 : 0 < ζ)
    (hζKw : ζ * ((costsKw P.natDegree : ℝ) + 3) ≤ csmp3Tau P.natDegree)
    (hY1 : 1 ≤ (Yn : ℝ))
    (hXL : ((M : ℝ) * Yn) ^ P.natDegree ≤ (Yn : ℝ) ^ (ζ * Lstar))
    {C x₀ CR JS : ℝ} (hC : 0 ≤ C) (hx₀ : 0 ≤ x₀)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (hJS1 : 1 ≤ JS) (hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS)
    (eQ : ((A : ℝ) + 2) * (Yn : ℝ) ^ (0 : ℝ) ≤ (Yn : ℝ) ^ (ζ * ε))
    (ex₀ : 2 * (x₀ + JS + 2) * (Yn : ℝ) ^ (0 : ℝ) ≤ (Yn : ℝ) ^ (1 : ℝ))
    (eZ : (1 + csmp4Bp P) * (Yn : ℝ) ^ (2 * csmp3Tau P.natDegree + 2 * ζ) ≤ (Yn : ℝ) ^ (1 : ℝ))
    (eT : 2 * (Yn : ℝ) ^ (ζ / 10) ≤ (Yn : ℝ) ^ ζ)
    (J : Finset ℕ) (hJY : ∀ y ∈ J, Yn ≤ y ∧ y < 2 * Yn) (Anat L : ℕ)
    (hAY : (Yn : ℝ) ≤ Anat) (hAL : (Anat : ℝ) + L ≤ 2 * Yn + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (bad : Finset ℤ)
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖((Yn : ℝ) : ℂ)⁻¹ * intervalSum (Anat : ℤ) L F - ((Yn : ℝ) : ℂ)⁻¹ *
          ∑ n ∈ (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + (n : ℤ) ∉ bad),
            csampLocalMean ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ ⌊((Yn : ℝ) ^ ζ) ^ 2⌋₊
              (costlT ε ((Yn : ℝ) ^ ζ)) (csmp4Bp P)
              (costsWII a P.natDegree ((Yn : ℝ) ^ ζ) (costsMM M m₁ m₂) ((Anat : ℤ) + n)) F
              ((Anat : ℤ) + n)‖ ≤ C * ((Yn : ℝ) ^ ζ) ^ (-2 : ℝ))
    (hYnn : 0 ≤ (Yn : ℝ))
    (hw : ∀ y u, 0 ≤ costsWII a P.natDegree ((Yn : ℝ) ^ ζ) (costsMM M m₁ m₂) y u)
    (hOLH : OstrowskiLocalHypotheses a
      (costsShape P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 20 hυ hL) ε
      ((Yn : ℝ) ^ ζ)
      (costsData a (costsPP2 P hP1 hlead S jstar υ Lstar hυ hL b M m₁ m₂ hM)
        (csmp3Jg (Anat : ℤ) L bad) ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ Yn hYnn
        (costsWII a P.natDegree ((Yn : ℝ) ^ ζ) (costsMM M m₁ m₂)) hw)) :
    COstCharLocalRep a
      (costsShape P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 20 hυ hL) ε
      ((Yn : ℝ) ^ ζ) k θ (ccharEnum S) Yn
      (fun y => costsF a P S b θ Q₀ (m₁ * y) * conj (costsF a P S b θ Q₀ (m₂ * y))) J
      (C * ((Yn : ℝ) ^ ζ) ^ (-2 : ℝ) +
        2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          costsGBw a P hP1 hlead S jstar υ Lstar hυ hL b ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊ (costsJt2 ε ζ Lstar P.natDegree M Yn)
            ((m₁ * y : ℕ) : ℤ) ∨
          costsGBw a P hP1 hlead S jstar υ Lstar hυ hL b ε ((Yn : ℝ) ^ ζ)
            ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊ (costsJt2 ε ζ Lstar P.natDegree M Yn)
            ((m₂ * y : ℕ) : ℤ))).card : ℝ) / Yn +
        costsCTC2 A (2 * S.card) (csmp4Bp P) P.natDegree CR * (Yn : ℝ) ^ (-(ζ * ε)) +
        1 / Yn) := by
  -- notation
  set s := P.natDegree with hs_def
  set Y : ℝ := (Yn : ℝ) with hYdef
  set τ := csmp3Tau s with hτ_def
  set N : ℝ := Y ^ ζ with hN_def
  set Q : ℝ := costlQ ε N with hQ_def
  set H := costlH ε with hH_def
  set Mu := costlM Lstar ε with hMu_def
  set sh := costsShape s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 20 hυ hL with hsh
  set pp := costsPP2 P hP1 hlead S jstar υ Lstar hυ hL b M m₁ m₂ hM with hpp
  -- basic facts
  have hKw0 : (0 : ℝ) ≤ costsKw s := Nat.cast_nonneg _
  have hζτ : ζ ≤ τ := by nlinarith
  have hτ1 : τ ≤ 1 / 200 := csmp3Tau_le hP1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hY0 : 0 < Y := by linarith only [hY1]
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 hζ0.le
  have hQY : Q = Y ^ (ζ * ε) := by rw [hQ_def, costlQ, hN_def, ← Real.rpow_mul hY0.le]
  rw [Real.rpow_zero, mul_one] at eQ ex₀
  rw [Real.rpow_one] at ex₀ eZ
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hQA : (A : ℝ) + 1 < Q := by rw [hQY]; linarith only [eQ]
  have hQ2 : 2 ≤ Q := by rw [hQY]; linarith only [eQ, hA0]
  have hQ1 : 1 < Q := by linarith only [hQ2]
  have hQ0 : 0 < Q := by linarith only [hQ2]
  have hH1ε : 1 / ε ≤ H := Nat.le_ceil _
  have hH4 : 4 ≤ H := by
    have : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith only [hε1]
    exact_mod_cast this.trans hH1ε
  have hHM : H ≤ Mu := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith only [hL]) hε.le)
  have hεH : ε * H ≤ 2 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ε by positivity)
    have : ε * H < ε * (1 / ε + 1) := mul_lt_mul_of_pos_left h hε
    rw [mul_add, mul_one_div_cancel hε.ne', mul_one] at this
    linarith only [this, hε1]
  have hεM : Lstar ≤ ε * Mu := by
    have h := Nat.le_ceil (Lstar / ε)
    have : ε * (Lstar / ε) ≤ ε * Mu := mul_le_mul_of_nonneg_left h hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set Xr : ℝ := (M : ℝ) * Y with hXr
  have hYX : Y ≤ Xr := by rw [hXr]; nlinarith
  have hYp : ∀ p q : ℝ, p ≤ q → Y ^ p ≤ Y ^ q := fun p q h => costs_rpow_le hY1 h
  have hNp : ∀ p : ℝ, N ^ p = Y ^ (ζ * p) := fun p => by rw [hN_def, ← Real.rpow_mul hY0.le]
  have hQn : ∀ n : ℕ, Q ^ n = Y ^ (ζ * ε * n) := fun n => by
    rw [hQY, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
  have hmm0 : costsMM M m₁ m₂ 0 = m₁ := costsMM_zero hM₁
  have hmm1 : costsMM M m₁ m₂ 1 = m₂ := costsMM_one hM₂
  have hmmge := costsMM_ge M m₁ m₂
  have hmmle : ∀ i, costsMM M m₁ m₂ i ≤ 2 * (M : ℤ) := by
    intro i
    have : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases this with rfl | rfl
    · rw [hmm0]; omega
    · rw [hmm1]; omega
  -- the window `J_t`
  set UC := costlUpperCount sh ε with hUC_def
  have hHUC : H + UC = Mu := by show H + (Mu - H) = Mu; omega
  set Tstar : ℝ := Xr ^ s * Y ^ (-(1 / 100 : ℝ)) with hTstar
  have hYs : Y ^ (s : ℝ) ≤ Xr ^ s := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hY0.le hYX s
  have hYm : Y ^ (-(1 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
  have hTlo : Y ^ ((s : ℝ) + -(1 / 100)) ≤ Tstar := by
    rw [Real.rpow_add hY0]
    exact mul_le_mul_of_nonneg_right hYs (by positivity)
  have hThi : Tstar ≤ Y ^ (ζ * Lstar) := by
    have : Tstar ≤ Xr ^ s := by
      rw [hTstar]
      calc Xr ^ s * Y ^ (-(1 / 100 : ℝ)) ≤ Xr ^ s * 1 :=
            mul_le_mul_of_nonneg_left hYm (by positivity)
        _ = Xr ^ s := mul_one _
    exact this.trans hXL
  have hJspec := costs_Jt_spec (ε := ε) (N := N) (Tstar := Tstar) (H := H) (M := H + UC)
    hQ1.le (by
      rw [hQn]
      refine le_trans (hYp _ _ ?_) hTlo
      have : ζ * ε * H ≤ 2 * ζ := by nlinarith
      linarith only [this, hζτ, hτ1, hs1])
    (Nat.le_add_right _ _) (by
      rw [hHUC, hQn]
      refine hThi.trans (hYp _ _ ?_)
      have := mul_le_mul_of_nonneg_left hεM hζ0.le; linarith only [this])
  set Jt := costsJt ε N Tstar (H + UC) with hJt_def
  obtain ⟨hHJ, hJM, hQJ, hTQJ⟩ := hJspec
  -- integrality of the readings
  have hjj0 : ∀ j, (0 : ℝ) ≤ (pp.jj j : ℝ) := fun j => Nat.cast_nonneg _
  have hJSY : JS ≤ Y / 2 := by linarith only [ex₀, hx₀, hJS1]
  have hpos : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z →
      Y ≤ (pp.mm i : ℝ) * z + pp.jj j ∧ 0 ≤ pp.mm i * z + pp.jj j := by
    intro i j z hz
    have hzr : Y ≤ (z : ℝ) := hAY.trans (by exact_mod_cast hz)
    have hmi : (1 : ℝ) ≤ (pp.mm i : ℝ) := by
      have : (M : ℤ) ≤ pp.mm i := hmmge i
      have : (1 : ℤ) ≤ pp.mm i := le_trans (by exact_mod_cast hM) this
      exact_mod_cast this
    have hz0 : (0 : ℤ) ≤ z := le_trans (Int.natCast_nonneg _) hz
    constructor
    · have : (z : ℝ) ≤ (pp.mm i : ℝ) * z := by nlinarith
      have := hjj0 j
      linarith
    · have : (0 : ℤ) ≤ pp.mm i := le_trans (Int.natCast_nonneg _) (hmmge i)
      positivity
  have hx₀Y : x₀ ≤ Y := by linarith only [ex₀, hx₀, hJS1]
  have hVN : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z →
      ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z := fun i j z hz =>
    (costs_VN_spec pp rfl rfl rfl hPI (fun x hx => (hRmono x x hx le_rfl).1) i j z
      (hpos i j z hz).2 (hx₀Y.trans (hpos i j z hz).1)).2.1
  -- the summands
  set G : ℕ → ℂ := fun y => costsF a P S b θ Q₀ (m₁ * y) *
    conj (costsF a P S b θ Q₀ (m₂ * y)) with hG_def
  have hGn : ∀ n, ‖G n‖ ≤ 1 := fun n => by
    simp only [hG_def]
    rw [norm_mul, Complex.norm_conj]
    have h1 : ‖costsF a P S b θ Q₀ (m₁ * n)‖ = 1 := by
      simp only [costsF]; rw [eR_eq_e, GelfondSarnak.norm_e]
    have h2 : ‖costsF a P S b θ Q₀ (m₂ * n)‖ = 1 := by
      simp only [costsF]; rw [eR_eq_e, GelfondSarnak.norm_e]
    rw [h1, h2]; norm_num
  have hng2 : sh.ng = 2 := rfl
  have hGact : ∀ n < L, G ((Anat : ℤ) + n).toNat = costsAct a pp θ Q₀ ((Anat : ℤ) + n) := by
    intro n _
    unfold costsAct
    rw [costs_act_two (sh := sh) hng2]
    have hzr : Y ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by
      push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [this, hAY]
    have hmz : ∀ i : Fin 2, x₀ ≤ ((costsMM M m₁ m₂ i : ℤ) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by
      intro i
      have h0 : (0 : ℝ) ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by linarith only [hzr, hY0]
      have hmi : (1 : ℝ) ≤ ((costsMM M m₁ m₂ i : ℤ) : ℝ) := by
        have : (1 : ℤ) ≤ costsMM M m₁ m₂ i := le_trans (by exact_mod_cast hM) (hmmge i)
        exact_mod_cast this
      have : (((Anat : ℤ) + n : ℤ) : ℝ) ≤
          ((costsMM M m₁ m₂ i : ℤ) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by nlinarith
      linarith only [this, hzr, hx₀Y]
    have hmi0 : ∀ i : Fin 2, 0 ≤ costsMM M m₁ m₂ i := fun i =>
      le_trans (Int.natCast_nonneg _) (hmmge i)
    have h0 := costs_copy_F a hPI hP1 (hlead := hlead) (S := S) (ng := 2) (hng := Or.inr rfl)
      (jstar := jstar) (υ := υ) (Lstar := Lstar) (sB := 1) (C₁ := 20) (hυ := hυ) (hL := hL)
      (b := b) (θ := θ) (Q₀ := Q₀) (mm := costsMM M m₁ m₂) (hmm := costsMM_ne hM m₁ m₂)
      (fun x hx => (hRmono x x hx le_rfl).1) 0 (hmi0 0)
      ((Anat : ℤ) + n) (by positivity) (hmz 0)
    have h1 := costs_copy_F a hPI hP1 (hlead := hlead) (S := S) (ng := 2) (hng := Or.inr rfl)
      (jstar := jstar) (υ := υ) (Lstar := Lstar) (sB := 1) (C₁ := 20) (hυ := hυ) (hL := hL)
      (b := b) (θ := θ) (Q₀ := Q₀) (mm := costsMM M m₁ m₂) (hmm := costsMM_ne hM m₁ m₂)
      (fun x hx => (hRmono x x hx le_rfl).1) 1 (hmi0 1)
      ((Anat : ℤ) + n) (by positivity) (hmz 1)
    refine Eq.trans ?_ (congrArg₂ (fun u v => u * conj v) h0 h1).symm
    simp only [hG_def]
    rw [hmm0, hmm1, Int.toNat_natCast, Int.toNat_natCast]
  -- the grid-bad count
  set R := ⌈Q ^ (5 : ℕ)⌉₊ with hR_def
  have hQ5 : (32 : ℝ) ≤ Q ^ (5 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 5
    norm_num at this; linarith only [this]
  have hR5 : Q ^ (5 : ℕ) ≤ (R : ℝ) := Nat.le_ceil _
  have hRpos : 0 < R := by
    have : (0 : ℝ) < R := by linarith only [hR5, hQ5]
    exact_mod_cast this
  set G12s := (Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
    costsGBw a P hP1 hlead S jstar υ Lstar hυ hL b ε N R Jt ((m₁ * y : ℕ) : ℤ) ∨
    costsGBw a P hP1 hlead S jstar υ Lstar hυ hL b ε N R Jt ((m₂ * y : ℕ) : ℤ)) with hG12s
  have hGB : (((range L).filter (fun n : ℕ =>
      costsGridBad a pp ε N R Jt ((Anat : ℤ) + n))).card : ℝ) ≤ (G12s.card : ℝ) := by
    have hle : ((range L).filter (fun n : ℕ =>
        costsGridBad a pp ε N R Jt ((Anat : ℤ) + n))).card ≤ G12s.card := by
      refine Finset.card_le_card_of_injOn (fun n => Anat + n) ?_ ?_
      · intro n hn
        have hn' : n ∈ (range L).filter (fun n : ℕ =>
            costsGridBad a pp ε N R Jt ((Anat : ℤ) + n)) := hn
        rw [Finset.mem_filter, Finset.mem_range] at hn'
        obtain ⟨hnL, hgb⟩ := hn'
        have hJ : Anat + n ∈ J := by
          have h := hsub (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnL, rfl⟩)
          have e : ((Anat : ℤ) + n).toNat = Anat + n := by omega
          rwa [e] at h
        obtain ⟨h1, h2⟩ := hJY _ hJ
        show Anat + n ∈ G12s
        rw [hG12s, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨h1, h2⟩, ?_⟩
        obtain ⟨i, hi⟩ := costs_gridBad_pair P hP1 hlead S jstar υ Lstar hυ hL b M m₁ m₂ hM
          ε N R Jt _ hgb
        have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi2 with rfl | rfl
        · left
          have e : costsMM M m₁ m₂ 0 * ((Anat : ℤ) + n) = ((m₁ * (Anat + n) : ℕ) : ℤ) := by
            rw [hmm0]; push_cast; ring
          rw [← e]; exact hi
        · right
          have e : costsMM M m₁ m₂ 1 * ((Anat : ℤ) + n) = ((m₂ * (Anat + n) : ℕ) : ℤ) := by
            rw [hmm1]; push_cast; ring
          rw [← e]; exact hi
      · intro n₁ _ n₂ _ h
        simp only at h; omega
    exact_mod_cast hle
  -- the high words
  set U := ⌊Y ^ (2 * τ)⌋₊ with hU_def
  set Z := ⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N with hZ_def
  obtain ⟨hZb, -⟩ := costs_Z_bound (csmp4Bp P) hY1 hζ0 hε hε1 (csmp3Tau_pos s).le eT
  have hZb' : (Z : ℝ) ≤ (1 + (csmp4Bp P : ℝ)) * Y ^ (2 * τ + 2 * ζ) := hZb
  have hZY : (Z : ℝ) ≤ Y := hZb'.trans eZ
  set Lp := costlh a ε N Jt with hLp_def
  have hJt1 : 1 ≤ Jt := by omega
  obtain ⟨hqLp, hLp1⟩ := costs_q_high hb hQ1 hJt1
  have hmono : ∀ i j, Monotone (fun n : ℕ => costsVN pp i j ((Anat : ℤ) + n)) := fun i j =>
    costs_VN_mono pp rfl rfl rfl (fun x x' hx hxx' => (hRmono x x' hx hxx').2) i j _
      (le_trans (Int.natCast_nonneg _) (hmmge i)) (hx₀Y.trans (hpos i j _ le_rfl).1)
  set Dmax := ⌊2 * CR * (9 * Xr) ^ s⌋₊ with hDmax
  have hD : ∀ i j, costsVN pp i j ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) ≤
      costsVN pp i j (Anat : ℤ) + Dmax := by
    intro i j
    have hz1 := hpos i j (Anat : ℤ) le_rfl
    have hz2 := hpos i j ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) (by omega)
    have hmi0 : (0 : ℝ) ≤ (pp.mm i : ℝ) := by
      have : (0 : ℤ) ≤ pp.mm i := le_trans (Int.natCast_nonneg _) (hmmge i)
      exact_mod_cast this
    have hmi2 : (pp.mm i : ℝ) ≤ 2 * M := by
      have : pp.mm i ≤ 2 * (M : ℤ) := hmmle i
      exact_mod_cast this
    have hLZ0 : (0 : ℝ) ≤ ((L + Z : ℕ) : ℝ) := Nat.cast_nonneg _
    refine (costs_VN_incr pp rfl rfl rfl (fun x hx => (hRmono x x hx le_rfl).1) hCR i j
      (Anat : ℤ) ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) (hx₀Y.trans hz1.1) (hY1.trans hz1.1) ?_
      (hVN i j _ le_rfl) (hVN i j _ (by omega))).trans
      (Nat.add_le_add_left (Nat.floor_mono ?_) _)
    · have : (((Anat : ℤ) : ℤ) : ℝ) ≤ (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast; push_cast at hLZ0; linarith only [hLZ0]
      have := mul_le_mul_of_nonneg_left this hmi0
      linarith only [this]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by linarith only [hz2.1, hY0])
      have hjj : (pp.jj j : ℝ) ≤ JS := hjjJ j
      have h4 : (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) ≤ 4 * Y := by
        push_cast; linarith only [hAL, hZY, hY1]
      have h40 : (0 : ℝ) ≤ (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast; positivity
      have h5 : (pp.mm i : ℝ) * (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) ≤ 2 * M * (4 * Y) :=
        mul_le_mul hmi2 h4 (by push_cast; positivity) (by positivity)
      have h6 : Y ≤ Xr := hYX
      rw [hXr] at h6 ⊢
      linarith only [h5, hjj, hJSY, h6, hY0]
  have hTCc := costs_termchange_card hb pp (Anat : ℤ) L Lp Z hLp1 hmono Dmax hD
  have hDm : (Dmax : ℝ) ≤ (2 * CR * 9 ^ s) * Xr ^ s := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_); rw [mul_pow]; ring
  have hq1 : (q a Lp : ℝ) ≤ ((A : ℝ) + 1) * q a (Lp - 1) := by
    have := cost_q_succ_le hb (Lp - 1)
    rw [Nat.sub_add_cancel hLp1] at this
    exact_mod_cast this
  have hDb := costs_D_bound (Dm := (Dmax : ℝ)) (q0 := (q a (Lp - 1) : ℝ)) (q1 := (q a Lp : ℝ))
    (Q := Q) (QJ := Q ^ Jt) (Tst := Tstar) (Xs := Xr ^ s) (Y := Y) (CR5 := 2 * CR * 9 ^ s)
    (A := (A : ℝ)) hA0 (by positivity) hqLp hq1 hTQJ rfl hY1 hQ1.le hDm (by positivity)
  have hD' : (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1 ≤
      (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2) * Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ) := by
    have h1 : (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) ≤
        ((Dmax : ℝ) + q a Lp) / q a (Lp - 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := Dmax + q a Lp) (n := q a (Lp - 1))
      push_cast at this; exact this
    have hQY1 : 1 ≤ Q * Y ^ (1 / 100 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hQ1.le (Real.one_le_rpow hY1 (by norm_num))
    rw [← hQY]
    calc (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1
        ≤ (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 1) * Q * Y ^ (1 / 100 : ℝ) +
          Q * Y ^ (1 / 100 : ℝ) := by linarith only [h1, hDb, hQY1]
      _ = (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2) * Q * Y ^ (1 / 100 : ℝ) := by ring
  have hW : ∀ y u, costsWII a s N (costsMM M m₁ m₂) y u ≤ N ^ ((costsKw s : ℕ) : ℝ) :=
    fun y u => costs_weight_le (g := 2) (by norm_num) (Finset.Icc 1 s) hN1 _ (y : ℝ) u
  have hTCerr := costs_tc_err (W := N ^ ((costsKw s : ℕ) : ℝ))
    (TC := ((sh.ng * sh.nS : ℕ) : ℝ) *
      ((Z : ℝ) * ((((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1)))
    (Z := (Z : ℝ)) (D := (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1)
    (nS := ((sh.ng * sh.nS : ℕ) : ℝ)) (Bp := (csmp4Bp P : ℝ))
    (cD := 2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2) (ζ := ζ) (ε := ε) (τ := τ)
    (Kw := ((costsKw s : ℕ) : ℝ)) hY1 hζ0 (by linarith only [hε1]) hζKw hτ1
    (le_of_eq (hNp _)) (by positivity) le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _) hZb'
    (by positivity) hD' (Nat.cast_nonneg _) (by positivity)
  -- the representation
  have hrep := costs_rep_counted hb (sh := sh) (k := k) (θ := θ) hQA (by omega) hHJ hJM hY0
    pp Q₀ hQ₀ (Anat : ℤ) (Int.natCast_nonneg _) L bad U (costsWII a s N (costsMM M m₁ m₂)) hw
    hW hOLH htr hRpos hVN G hGn hGact J hsub hdiff hGB hTCc
  have hrep' : COstCharLocalRep a sh ε N k θ pp.jj Y G J (C * N ^ (-2 : ℝ) +
      2 * (G12s.card : ℝ) / Y +
      N ^ ((costsKw s : ℕ) : ℝ) * (((sh.ng * sh.nS : ℕ) : ℝ) *
        ((Z : ℝ) * ((((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1))) / Y + 1 / Y) := hrep
  refine costs_rep_mono hrep' ?_
  have hCTC : costsCTC2 A (2 * S.card) (csmp4Bp P) s CR = ((sh.ng * sh.nS : ℕ) : ℝ) *
      (1 + (csmp4Bp P : ℝ)) * (2 * CR * 9 ^ s * ((A : ℝ) + 1) + A + 2) := rfl
  have key : C * N ^ (-2 : ℝ) + 2 * (G12s.card : ℝ) / Y +
      N ^ ((costsKw s : ℕ) : ℝ) * (((sh.ng * sh.nS : ℕ) : ℝ) *
        ((Z : ℝ) * ((((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1))) / Y + 1 / Y ≤
      C * N ^ (-2 : ℝ) + 2 * (G12s.card : ℝ) / Y +
        costsCTC2 A (2 * S.card) (csmp4Bp P) s CR * Y ^ (-(ζ * ε)) + 1 / Y := by
    rw [hCTC]; linarith only [hTCerr]
  exact key

end GelfondSarnak.PisotNumeration.COst
