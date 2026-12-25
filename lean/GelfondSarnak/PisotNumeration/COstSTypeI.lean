import GelfondSarnak.PisotNumeration.COstSTypeIe
import GelfondSarnak.PisotNumeration.COstSBad

/-!
# Ostrowski sampling: Type I

Paper, proof of Proposition `c:ostrowski-sampling`, Type I (`g = 1`, `1 ≤ m_1 ≤ X^{2b}`,
`Y = X/m_1`, `N = Y^{ζ_1}`): every interval `J ⊆ [Y, 2Y)` is a box `[A₀, A₀ + L)` plus at most
one point; boxes with `L < Y^{1−c'}` are represented by the empty measure; on a long box the
weighted translation, the four tests (`costs_typeI_box`), the grid readings of the upper windows
`H < r ≤ J_t` (`Q^{J_t} ≤ X^s Y^{-1/100} < Q^{J_t+1}`) and the constant high words give the
representation with error `O(N^{-2} + Q^{-4} + Q^6 Y^{-κ} + N^{K_w+2} Y^{2τ+1/50 - 1}) =
O(Y^{-ζ_1 ε})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset Filter

variable {a : ℕ → ℕ} {A : ℕ}

/-- The cut exponent `c' = 1/(200(s+1))` of the long boxes. -/
def costsCut (s : ℕ) : ℝ := 1 / (200 * ((s : ℝ) + 1))

theorem costsCut_pos (s : ℕ) : 0 < costsCut s := by unfold costsCut; positivity

theorem costsCut_le (s : ℕ) : costsCut s ≤ 1 / 200 := by
  unfold costsCut
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  linarith

theorem costs_cut_s (s : ℕ) : costsCut s * s ≤ 1 / 200 := by
  unfold costsCut
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `ζ_1 (K_w + 3) ≤ τ`, `ζ_1 ≤ τ`. -/
theorem costs_zeta_facts (s : ℕ) :
    costsZeta1 s * ((costsKw s : ℝ) + 3) ≤ csmp3Tau s ∧ costsZeta1 s ≤ csmp3Tau s := by
  have hK1 : (1 : ℝ) ≤ costsK s := by exact_mod_cast costsK_one_le s
  have hKK : (costsK s : ℝ) ≤ (costsK s : ℝ) ^ 12 := le_self_pow₀ hK1 (by norm_num)
  have hKw : (costsKw s : ℝ) + 3 ≤ costsK s := by exact_mod_cast costs_Kw_le s
  have hζ : costsZeta1 s * (costsK s : ℝ) ^ 12 = csmp3Tau s := by
    unfold costsZeta1; field_simp
  have hζ0 := costsZeta1_pos s
  constructor
  · calc costsZeta1 s * ((costsKw s : ℝ) + 3) ≤ costsZeta1 s * (costsK s : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_left (hKw.trans hKK) hζ0.le
      _ = csmp3Tau s := hζ
  · calc costsZeta1 s = costsZeta1 s * 1 := (mul_one _).symm
      _ ≤ costsZeta1 s * (costsK s : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) hζ0.le
      _ = csmp3Tau s := hζ

/-- The grid-bad constant. -/
def costsCGB (A nS UC : ℕ) : ℝ := 6 * ((1 * nS * UC : ℕ) : ℝ) * costsCA A * ((A : ℝ) + 1)

/-- The high-word constant. -/
def costsCTC (A nS Bp s : ℕ) (CR : ℝ) : ℝ :=
  (nS : ℝ) * (1 + Bp) * (2 * CR * 5 ^ s * ((A : ℝ) + 1) + A + 2)

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:ostrowski-sampling, Type I: one long box represented on `J`. -/
theorem costs_typeI_long (hb : Bounded a A) (P : Polynomial ℚ) (hPI : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (S : Finset ℕ)
    (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) {υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar)
    (hLs : 2 * (P.natDegree : ℝ) ≤ Lstar * costsZeta1 P.natDegree)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) (jstar : Fin S.card)
    (m₁ : ℕ) (hm₁ : 1 ≤ m₁) {ε : ℝ} (hε : 0 < ε) (hεE : ε ≤ costsEps0 P.natDegree)
    {κ κ' L₀ : ℝ}
    (hgb : ∀ (ε N : ℝ), (A : ℝ) + 1 < costlQ ε N → 4 ≤ costlH ε →
      ∀ {sh : COstLShape} (pp : COstSPoly sh), sh.s = P.natDegree → ∀ (Jt R : ℕ), 16 ≤ R →
      (R : ℝ) ≤ 2 * costlQ ε N ^ (5 : ℕ) → ∀ L : ℕ, L₀ ≤ L → ∀ A₀ : ℤ,
      (∀ i j (z : ℤ), A₀ ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z) →
      ∀ Λ : ℝ, (∀ i, |(pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| ≤ Λ) →
      (R : ℝ) * Λ ≤ 4 * costlQ ε N ^ (costlH ε + 1) * (L : ℝ) ^ (-(costsZeta1 P.natDegree / 2)) →
      ((A : ℝ) + 1) ^ 2 * costlQ ε N ^ Jt * R * pp.Bp ≤
        (L : ℝ) ^ ((P.natDegree : ℝ) - costsZeta1 P.natDegree / 2) →
      (((range L).filter (fun n : ℕ => costsGridBad a pp ε N R Jt (A₀ + n))).card : ℝ) ≤
        (sh.ng * sh.nS * costlUpperCount sh ε : ℕ) *
          (costsCA A * (((A : ℝ) + 1) * costlQ ε N) * (L / R + R * (L : ℝ) ^ (1 - κ))))
    (hκ' : κ' ≤ κ) (hκ'0 : 0 < κ') (hκ'1 : κ' ≤ 1 / 2)
    (h7 : 7 * (costsZeta1 P.natDegree * ε) ≤ κ')
    {C Y₀b Ca JS : ℝ}
    (hbox : ∀ Y : ℝ, Y₀b ≤ Y →
      ∀ (sh : COstLShape), sh.s = P.natDegree → sh.ng = 1 → (P.natDegree = 1 → sh.nS = 1) →
        2 ≤ sh.massBound → 1 ≤ sh.slopeBound → 20 ≤ sh.C₁ →
      ∀ pp : COstSPoly sh, pp.Bp = csmp4Bp P → (∀ l ≤ sh.s, |(pp.cf l : ℝ)| ≤ Ca) →
        (∀ j, (pp.jj j : ℝ) ≤ JS) → Function.Injective pp.jj → (∀ i, 1 ≤ pp.mm i) →
        (∀ i, |(pp.mm i : ℝ)| ^ P.natDegree ≤ (Y ^ costsZeta1 P.natDegree) ^ (1 / 1000 : ℝ)) →
      ∀ (A₀ : ℤ) (L : ℕ), Y / 2 ≤ A₀ →
        (Y ^ costsZeta1 P.natDegree) ^ ((costsK P.natDegree : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
            Y * (Y ^ costsZeta1 P.natDegree) ^ (-(10 * (costsK P.natDegree : ℝ))) ∧
        (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
            ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
                ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                  csampLocalMean ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊
                    ⌊(Y ^ costsZeta1 P.natDegree) ^ 2⌋₊ (costlT ε (Y ^ costsZeta1 P.natDegree))
                    pp.Bp (costsWI a P.natDegree (Y ^ costsZeta1 P.natDegree) (A₀ + n)) F
                    (A₀ + n)‖ ≤
              C * (Y ^ costsZeta1 P.natDegree) ^ (-2 : ℝ)) ∧
        ∃ (hY : 0 ≤ Y) (hw : ∀ y u, 0 ≤ costsWI a P.natDegree (Y ^ costsZeta1 P.natDegree) y u),
          OstrowskiLocalHypotheses a sh ε (Y ^ costsZeta1 P.natDegree)
            (costsData a pp (csmp3Jg A₀ L bad) ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊ Y hY
              (costsWI a P.natDegree (Y ^ costsZeta1 P.natDegree)) hw))
    (hC : 0 ≤ C) {x₀ CR : ℝ} (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca)
    (hx₀ : 0 ≤ x₀)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (hJS1 : 1 ≤ JS) (hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS)
    {X Y : ℝ} (hXY : X = m₁ * Y) (hY1 : 1 ≤ Y)
    (hms : (m₁ : ℝ) ^ P.natDegree ≤ (Y ^ costsZeta1 P.natDegree) ^ (1 / 1000 : ℝ))
    (hYb : Y₀b ≤ Y)
    (eQ : ((A : ℝ) + 2) * Y ^ (0 : ℝ) ≤ Y ^ (costsZeta1 P.natDegree * ε))
    (eL₀ : L₀ * Y ^ (0 : ℝ) ≤ Y ^ (1 - costsCut P.natDegree))
    (ex₀ : 2 * (x₀ + JS + 2) * Y ^ (0 : ℝ) ≤ Y ^ (1 : ℝ))
    (eup : Ca * Y ^ (costsZeta1 P.natDegree * (5 * ε + 1 / 1000)) ≤
      Y ^ (costsZeta1 P.natDegree / 2))
    (elow : 2 * ((A : ℝ) + 1) ^ 2 * csmp4Bp P *
        Y ^ (costsZeta1 P.natDegree * (5 * ε + 1 / 1000) + P.natDegree - 1 / 100) ≤
      Y ^ ((1 - costsCut P.natDegree) * (P.natDegree - costsZeta1 P.natDegree / 2)))
    (eZ : (1 + csmp4Bp P) * Y ^ (2 * csmp3Tau P.natDegree + 2 * costsZeta1 P.natDegree) ≤
      Y ^ (1 : ℝ))
    (eT : 2 * Y ^ (costsZeta1 P.natDegree / 10) ≤ Y ^ costsZeta1 P.natDegree)
    (J : Finset ℕ) (Anat L : ℕ) (hAY : Y ≤ Anat) (hLY : (L : ℝ) ≤ Y)
    (hAL : (Anat : ℝ) + L ≤ 2 * Y + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hLlong : Y ^ (1 - costsCut P.natDegree) ≤ L) :
    COstCharLocalRep a (costsShape P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 20 hυ hL)
      ε (Y ^ costsZeta1 P.natDegree) k θ (ccharEnum S) Y
      (fun y => costsF a P S b θ Q₀ (m₁ * y)) J
      ((C + costsCGB A S.card (costlM Lstar ε - costlH ε) +
        costsCTC A S.card (csmp4Bp P) P.natDegree CR + 1) *
          Y ^ (-(costsZeta1 P.natDegree * ε))) := by
  -- notation
  set s := P.natDegree with hs_def
  set ζ := costsZeta1 s with hζ_def
  set τ := csmp3Tau s with hτ_def
  set c' := costsCut s with hc'_def
  set N : ℝ := Y ^ ζ with hN_def
  set Q : ℝ := costlQ ε N with hQ_def
  set H := costlH ε with hH_def
  set M := costlM Lstar ε with hM_def
  have hm₁0 : (m₁ : ℤ) ≠ 0 := by exact_mod_cast (show m₁ ≠ 0 by omega)
  set sh := costsShape s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 20 hυ hL with hsh
  set pp := costsPP P hP1 hlead S 1 (Or.inl rfl) jstar υ Lstar 1 20 hυ hL b
    (fun _ => (m₁ : ℤ)) (fun _ => hm₁0) with hpp
  -- basic facts
  have hζ0 : 0 < ζ := costsZeta1_pos s
  obtain ⟨hζKw, hζτ⟩ := costs_zeta_facts s
  have hτ1 : τ ≤ 1 / 200 := csmp3Tau_le hP1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hε1 : ε ≤ 1 / 100000 := hεE.trans (min_le_left _ _)
  have hY0 : 0 < Y := by linarith only [hY1]
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 hζ0.le
  have hN0 : 0 < N := by linarith
  have hQY : Q = Y ^ (ζ * ε) := by rw [hQ_def, costlQ, hN_def, ← Real.rpow_mul hY0.le]
  rw [Real.rpow_zero, mul_one] at eQ eL₀ ex₀
  rw [Real.rpow_one] at ex₀ eZ
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hQA : (A : ℝ) + 1 < Q := by rw [hQY]; linarith
  have hQ2 : 2 ≤ Q := by rw [hQY]; linarith
  have hQ1 : 1 < Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hH1ε : 1 / ε ≤ H := Nat.le_ceil _
  have hH4 : 4 ≤ H := by
    have : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    exact_mod_cast this.trans hH1ε
  have hHM : H ≤ M := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hε.le)
  have hεH : ε * H ≤ 2 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ε by positivity)
    have : ε * H < ε * (1 / ε + 1) := mul_lt_mul_of_pos_left h hε
    rw [mul_add, mul_one_div_cancel hε.ne', mul_one] at this
    linarith
  have hεM : Lstar ≤ ε * M := by
    have h := Nat.le_ceil (Lstar / ε)
    have : ε * (Lstar / ε) ≤ ε * M := mul_le_mul_of_nonneg_left h hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hUC : costlUpperCount sh ε = M - H := rfl
  -- `X`
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hYX : Y ≤ X := by rw [hXY]; nlinarith
  have hX1 : 1 ≤ X := le_trans hY1 hYX
  have hX0 : 0 < X := by linarith
  -- facts on `rpow`
  have hYp : ∀ p q : ℝ, p ≤ q → Y ^ p ≤ Y ^ q := fun p q h => costs_rpow_le hY1 h
  have hNp : ∀ p : ℝ, N ^ p = Y ^ (ζ * p) := fun p => by rw [hN_def, ← Real.rpow_mul hY0.le]
  have hQn : ∀ n : ℕ, Q ^ n = Y ^ (ζ * ε * n) := fun n => by
    rw [hQY, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
  -- the box
  have hA₀ : Y / 2 ≤ ((Anat : ℤ) : ℝ) := by push_cast; linarith
  have hL1 : (1 : ℝ) ≤ L := by
    refine le_trans ?_ hLlong
    exact Real.one_le_rpow hY1 (by have := costsCut_le s; linarith)
  have hLK : N ^ ((costsK s : ℝ) ^ 11) ≤ L := by
    rw [hNp]
    refine le_trans (hYp _ _ ?_) hLlong
    have := costs_zetaK hζ0 (le_refl ζ)
    have := costsCut_le s
    linarith
  have hmms : ∀ i, |(pp.mm i : ℝ)| ^ s ≤ N ^ (1 / 1000 : ℝ) := fun i => by
    show |((m₁ : ℤ) : ℝ)| ^ s ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact hms
  obtain ⟨bad, -, htr, hYnn, hw, hOLH⟩ := hbox Y hYb sh rfl rfl hS1 le_rfl le_rfl le_rfl pp rfl
    (fun l hl => hCa l hl) hjjJ (csmp4_ccharEnum_injective S)
    (fun i => by show (1 : ℤ) ≤ m₁; exact_mod_cast hm₁) hmms (Anat : ℤ) L hA₀ hLK hLY
  -- the window `J_t`
  set UC := costlUpperCount sh ε with hUC_def
  have hHUC : H + UC = M := by show H + (M - H) = M; omega
  set Tstar : ℝ := X ^ s * Y ^ (-(1 / 100 : ℝ)) with hTstar
  have hYs : Y ^ (s : ℝ) ≤ X ^ s := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hY0.le hYX s
  have hXs : X ^ s ≤ Y ^ (ζ / 1000 + s) := by
    rw [hXY, mul_pow, Real.rpow_add hY0, Real.rpow_natCast]
    have : (m₁ : ℝ) ^ s ≤ Y ^ (ζ / 1000) := by
      rw [show ζ / 1000 = ζ * (1 / 1000) by ring, Real.rpow_mul hY0.le]; exact hms
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hYm : Y ^ (-(1 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
  have hTlo : Y ^ ((s : ℝ) + -(1 / 100)) ≤ Tstar := by
    rw [Real.rpow_add hY0]
    exact mul_le_mul_of_nonneg_right hYs (by positivity)
  have hThi : Tstar ≤ Y ^ (ζ / 1000 + s) := by
    have : Tstar ≤ X ^ s := by
      rw [hTstar]
      calc X ^ s * Y ^ (-(1 / 100 : ℝ)) ≤ X ^ s * 1 :=
            mul_le_mul_of_nonneg_left hYm (by positivity)
        _ = X ^ s := mul_one _
    exact this.trans hXs
  have hJspec := costs_Jt_spec (ε := ε) (N := N) (Tstar := Tstar) (H := H) (M := H + UC)
    hQ1.le (by
      rw [hQn]
      refine le_trans (hYp _ _ ?_) hTlo
      have : ζ * ε * H ≤ 2 * ζ := by nlinarith
      linarith only [this, hζτ, hτ1, hs1])
    (Nat.le_add_right _ _) (by
      rw [hHUC, hQn]
      refine hThi.trans (hYp _ _ ?_)
      have h1 : ζ * Lstar ≤ ζ * ε * M := by
        have := mul_le_mul_of_nonneg_left hεM hζ0.le; linarith only [this]
      have h2 : ζ ≤ 1 := hζτ.trans (by linarith only [hτ1])
      linarith only [h1, h2, hLs, hs1])
  set Jt := costsJt ε N Tstar (H + UC) with hJt_def
  obtain ⟨hHJ, hJM, hQJ, hTQJ⟩ := hJspec
  -- integrality of the readings
  have hjj0 : ∀ j, (0 : ℝ) ≤ (pp.jj j : ℝ) := fun j => Nat.cast_nonneg _
  have hJSY : JS ≤ Y / 2 := by linarith only [ex₀, hx₀, hJS1]
  have hpos : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z →
      Y ≤ (pp.mm i : ℝ) * z + pp.jj j ∧ 0 ≤ pp.mm i * z + pp.jj j := by
    intro i j z hz
    have hzr : Y ≤ (z : ℝ) := hAY.trans (by exact_mod_cast hz)
    have hmi : (pp.mm i : ℝ) = m₁ := by show ((m₁ : ℤ) : ℝ) = m₁; push_cast; rfl
    constructor
    · rw [hmi]
      have : (z : ℝ) ≤ m₁ * z := by nlinarith
      have := hjj0 j
      linarith
    · have hm : pp.mm i = (m₁ : ℤ) := rfl
      have hz0 : (0 : ℤ) ≤ z := le_trans (Int.natCast_nonneg _) hz
      rw [hm]; positivity
  have hx₀Y : x₀ ≤ Y := by linarith only [ex₀, hx₀, hJS1]
  have hVN : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z →
      ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z := fun i j z hz =>
    (costs_VN_spec pp rfl rfl rfl hPI (fun x hx => (hRmono x x hx le_rfl).1) i j z
      (hpos i j z hz).2 (hx₀Y.trans (hpos i j z hz).1)).2.1
  -- the summands
  set G : ℕ → ℂ := fun y => costsF a P S b θ Q₀ (m₁ * y) with hG_def
  have hGn : ∀ n, ‖G n‖ ≤ 1 := fun n => by
    simp only [hG_def, costsF]; rw [eR_eq_e, GelfondSarnak.norm_e]
  have hng1 : sh.ng = 1 := rfl
  have hGact : ∀ n < L, G ((Anat : ℤ) + n).toNat = costsAct a pp θ Q₀ ((Anat : ℤ) + n) := by
    intro n _
    unfold costsAct
    rw [costs_act_one (sh := sh) hng1]
    have hzr : Y ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by
      push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [this, hAY]
    have hmz : x₀ ≤ (((m₁ : ℤ)) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by
      have h0 : (0 : ℝ) ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by linarith only [hzr, hY0]
      have : (((Anat : ℤ) + n : ℤ) : ℝ) ≤ (((m₁ : ℤ)) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by
        rw [Int.cast_natCast]; nlinarith
      linarith only [this, hzr, hx₀Y]
    have h := costs_copy_F a hPI hP1 (hlead := hlead) (S := S) (ng := 1) (hng := Or.inl rfl)
      (jstar := jstar) (υ := υ) (Lstar := Lstar) (sB := 1) (C₁ := 20) (hυ := hυ) (hL := hL)
      (b := b) (θ := θ) (Q₀ := Q₀) (mm := fun _ => (m₁ : ℤ)) (hmm := fun _ => hm₁0)
      (fun x hx => (hRmono x x hx le_rfl).1) ⟨0, Nat.one_pos⟩ (Int.natCast_nonneg _)
      ((Anat : ℤ) + n) (by positivity) hmz
    refine Eq.trans ?_ h.symm
    simp only [hG_def]
    congr 1
  -- the grid-bad count
  set R := ⌈Q ^ (5 : ℕ)⌉₊ with hR_def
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
  have hRpos : 0 < R := by omega
  have hLL₀ : L₀ ≤ (L : ℝ) := eL₀.trans hLlong
  have hB1 : (1 : ℝ) ≤ csmp4Bp P := by exact_mod_cast csmp4Bp_pos P
  have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans (hCa 0 (Nat.zero_le _))
  have hΛ : ∀ i, |(pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| ≤
      Ca * N ^ (1 / 1000 : ℝ) := by
    intro i
    show |((csmp4A P s : ℤ) : ℝ) / (csmp4Bp P : ℝ) * (((m₁ : ℤ) : ℝ)) ^ s| ≤ _
    rw [abs_mul, abs_div, Int.cast_natCast, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have h1 : |(csmp4A P s : ℝ)| / csmp4Bp P ≤ Ca :=
      (div_le_self (abs_nonneg _) hB1).trans (hCa s le_rfl)
    exact mul_le_mul h1 hms (by positivity) hCa0
  have hεH : 1 ≤ ε * H := by
    have := (div_le_iff₀ hε).mp hH1ε; linarith only [this]
  have hζ1 : ζ ≤ 1 := hζτ.trans (by linarith only [hτ1])
  have hup := costs_up_bound (H := H) hY1 hL1 hLY hζ0 hε hεH (Nat.cast_nonneg R)
    (by rw [← hQY]; exact hR2) hCa0 eup
  have hT2 : Tstar ≤ Y ^ (ζ / 1000 + s + -(1 / 100)) := by
    rw [Real.rpow_add hY0]; exact mul_le_mul_of_nonneg_right hXs (by positivity)
  have hlow := costs_low_bound (s := s) (Ap := ((A : ℝ) + 1) ^ 2) (Bp := (csmp4Bp P : ℝ))
    hY1 hLlong (by have := costsCut_le s; linarith only [this]) (by linarith only [hζ1, hs1])
    (Nat.cast_nonneg R) (by rw [← hQY]; exact hR2) (by positivity) hQJ hT2 (by positivity)
    (by positivity) elow
  have hup' : (R : ℝ) * (Ca * N ^ (1 / 1000 : ℝ)) ≤ 4 * Q ^ (H + 1) * (L : ℝ) ^ (-(ζ / 2)) := by
    rw [hQY]; exact hup
  have hGB := hgb ε N hQA hH4 pp rfl Jt R hR16 hR2 L hLL₀ (Anat : ℤ) hVN _ hΛ hup' hlow
  have hGBerr := costs_gb_err (A := A)
    (B := ((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ)) hY1 hL1 hLY hQY
    (by positivity : 0 < ζ * ε) hR5 hR2 hκ' hκ'0 hκ'1 h7 (Nat.cast_nonneg _)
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
      (Int.natCast_nonneg m₁) (hx₀Y.trans (hpos i j _ le_rfl).1)
  set Dmax := ⌊2 * CR * (5 * X) ^ s⌋₊ with hDmax
  have hD : ∀ i j, costsVN pp i j ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) ≤
      costsVN pp i j (Anat : ℤ) + Dmax := by
    intro i j
    have hz1 := hpos i j (Anat : ℤ) le_rfl
    have hz2 := hpos i j ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) (by omega)
    have hmi : (pp.mm i : ℝ) = m₁ := by show ((m₁ : ℤ) : ℝ) = m₁; push_cast; rfl
    have hLZ0 : (0 : ℝ) ≤ ((L + Z : ℕ) : ℝ) := Nat.cast_nonneg _
    refine (costs_VN_incr pp rfl rfl rfl (fun x hx => (hRmono x x hx le_rfl).1) hCR i j
      (Anat : ℤ) ((Anat : ℤ) + ((L + Z : ℕ) : ℤ)) (hx₀Y.trans hz1.1) (hY1.trans hz1.1) ?_
      (hVN i j _ le_rfl) (hVN i j _ (by omega))).trans
      (Nat.add_le_add_left (Nat.floor_mono ?_) _)
    · rw [hmi]
      have : (((Anat : ℤ) : ℤ) : ℝ) ≤ (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) := by
        push_cast; push_cast at hLZ0; linarith only [hLZ0]
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ m₁ by positivity)
      linarith only [this]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by linarith only [hz2.1, hY0])
      rw [hmi, hXY]
      have hjj : (pp.jj j : ℝ) ≤ JS := hjjJ j
      have h4 : (((Anat : ℤ) + ((L + Z : ℕ) : ℤ) : ℤ) : ℝ) ≤ 4 * Y := by
        push_cast; linarith only [hAL, hZY, hY1]
      have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ m₁ by positivity)
      have h5 : Y ≤ (m₁ : ℝ) * Y := by nlinarith
      linarith only [this, hjj, hJSY, h5, hY0]
  have hTCc := costs_termchange_card hb pp (Anat : ℤ) L Lp Z hLp1 hmono Dmax hD
  have hDm : (Dmax : ℝ) ≤ (2 * CR * 5 ^ s) * X ^ s := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_); rw [mul_pow]; ring
  have hq1 : (q a Lp : ℝ) ≤ ((A : ℝ) + 1) * q a (Lp - 1) := by
    have := cost_q_succ_le hb (Lp - 1)
    rw [Nat.sub_add_cancel hLp1] at this
    exact_mod_cast this
  have hDb := costs_D_bound (Dm := (Dmax : ℝ)) (q0 := (q a (Lp - 1) : ℝ)) (q1 := (q a Lp : ℝ))
    (Q := Q) (QJ := Q ^ Jt) (Tst := Tstar) (Xs := X ^ s) (Y := Y) (CR5 := 2 * CR * 5 ^ s)
    (A := (A : ℝ)) hA0 (by positivity) hqLp hq1 hTQJ rfl hY1 hQ1.le hDm (by positivity)
  have hD' : (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1 ≤
      (2 * CR * 5 ^ s * ((A : ℝ) + 1) + A + 2) * Y ^ (ζ * ε) * Y ^ (1 / 100 : ℝ) := by
    have h1 : (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) ≤
        ((Dmax : ℝ) + q a Lp) / q a (Lp - 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := Dmax + q a Lp) (n := q a (Lp - 1))
      push_cast at this; exact this
    have hQY1 : 1 ≤ Q * Y ^ (1 / 100 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hQ1.le (Real.one_le_rpow hY1 (by norm_num))
    rw [← hQY]
    calc (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1
        ≤ (2 * CR * 5 ^ s * ((A : ℝ) + 1) + A + 1) * Q * Y ^ (1 / 100 : ℝ) +
          Q * Y ^ (1 / 100 : ℝ) := by linarith only [h1, hDb, hQY1]
      _ = (2 * CR * 5 ^ s * ((A : ℝ) + 1) + A + 2) * Q * Y ^ (1 / 100 : ℝ) := by ring
  have hW : ∀ y u, costsWI a s N y u ≤ N ^ ((costsKw s : ℕ) : ℝ) := fun y u =>
    costs_weight_le (g := 1) (by norm_num) {s} hN1 _ (y : ℝ) u
  have hTCerr := costs_tc_err (W := N ^ ((costsKw s : ℕ) : ℝ))
    (TC := ((sh.ng * sh.nS : ℕ) : ℝ) *
      ((Z : ℝ) * ((((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1)))
    (Z := (Z : ℝ)) (D := (((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1)
    (nS := ((sh.ng * sh.nS : ℕ) : ℝ)) (Bp := (csmp4Bp P : ℝ))
    (cD := 2 * CR * 5 ^ s * ((A : ℝ) + 1) + A + 2) (ζ := ζ) (ε := ε) (τ := τ)
    (Kw := ((costsKw s : ℕ) : ℝ)) hY1 hζ0 (by linarith only [hε1]) hζKw hτ1
    (le_of_eq (hNp _)) (by positivity) le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _) hZb'
    (by positivity) hD' (Nat.cast_nonneg _) (by positivity)
  -- the representation
  have hrep := costs_rep_counted hb (sh := sh) (k := k) (θ := θ) hQA (by omega) hHJ hJM hY0
    pp Q₀ hQ₀ (Anat : ℤ) (Int.natCast_nonneg _) L bad U (costsWI a s N) hw hW hOLH htr hRpos
    hVN G hGn hGact J hsub hdiff hGB hTCc
  have hrep' : COstCharLocalRep a sh ε N k θ pp.jj Y G J (C * N ^ (-2 : ℝ) +
      2 * (((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ) * (costsCA A *
        (((A : ℝ) + 1) * Q) * ((L : ℝ) / R + R * (L : ℝ) ^ (1 - κ)))) / Y +
      N ^ ((costsKw s : ℕ) : ℝ) * (((sh.ng * sh.nS : ℕ) : ℝ) *
        ((Z : ℝ) * ((((Dmax + q a Lp) / q a (Lp - 1) : ℕ) : ℝ) + 1))) / Y + 1 / Y) := hrep
  refine costs_rep_mono hrep' ?_
  obtain ⟨hsm1, hsm2⟩ := costs_small_pows hY1 hζ0 hζ1 hε (by linarith only [hε1])
  have hnS : ((sh.ng * sh.nS : ℕ) : ℝ) = S.card := by
    show ((1 * S.card : ℕ) : ℝ) = _; rw [one_mul]
  have hCGB : costsCGB A S.card (costlM Lstar ε - costlH ε) =
      6 * ((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ) * costsCA A * ((A : ℝ) + 1) := rfl
  have hCTC : costsCTC A S.card (csmp4Bp P) s CR = ((sh.ng * sh.nS : ℕ) : ℝ) *
      (1 + (csmp4Bp P : ℝ)) * (2 * CR * 5 ^ s * ((A : ℝ) + 1) + A + 2) := by
    rw [hnS]; rfl
  have hCN : C * N ^ (-2 : ℝ) ≤ C * Y ^ (-(ζ * ε)) := mul_le_mul_of_nonneg_left hsm1 hC
  have hfin : (C + costsCGB A S.card (costlM Lstar ε - costlH ε) +
      costsCTC A S.card (csmp4Bp P) s CR + 1) * Y ^ (-(ζ * ε)) =
      C * Y ^ (-(ζ * ε)) +
      6 * ((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ) * costsCA A * ((A : ℝ) + 1) *
        Y ^ (-(ζ * ε)) +
      ((sh.ng * sh.nS : ℕ) : ℝ) * (1 + (csmp4Bp P : ℝ)) *
        (2 * CR * 5 ^ s * ((A : ℝ) + 1) + A + 2) * Y ^ (-(ζ * ε)) + Y ^ (-(ζ * ε)) := by
    rw [hCGB, hCTC]; ring
  rw [hfin]
  have e1 : 2 * (((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ) * (costsCA A *
      (((A : ℝ) + 1) * Q) * ((L : ℝ) / R + R * (L : ℝ) ^ (1 - κ)))) / Y ≤
      6 * ((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ) * costsCA A * ((A : ℝ) + 1) *
        Y ^ (-(ζ * ε)) := hGBerr
  linarith only [hCN, e1, hTCerr, hsm2]

end GelfondSarnak.PisotNumeration.COst
