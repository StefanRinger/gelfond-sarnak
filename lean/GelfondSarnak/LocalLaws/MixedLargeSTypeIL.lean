import GelfondSarnak.LocalLaws.MixedLargeSTypeI

/-!
# Case Z, Type I: the representation on one long box

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Z, Type I: one long box `[A₀, A₀ + L)`, `L ≥ Y^{1-c'}`, of a summation interval `J` is
represented with error `O(Y^{-ζ_1 ε})`.

Modelled on `PisotNumeration.COst.costs_typeI_long` (file `PisotNumeration/COstSTypeI.lean`): the same window
`J_t`, grid-bad count and high-word count; in addition the step is `B_p D_0 u` (so the translates
reach `Z' ≤ D_0 Z ≤ N^{2r} Z`), the frame carries the ordinary labels, and all values are below
`N^{L_*} ≤ Q_a^{M_a}` (exact ordinary readings).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset Filter

set_option maxHeartbeats 8000000 in
open Classical in
/-- Paper: `cllt:mixed-translation`, `cllt:mixed-tests`, case Z, Type I: one long box
represented on `J`. -/
theorem mixeds_typeI_long (P : Polynomial ℚ) (hPI : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) {r : ℕ} (q : Fin r → ℕ)
    (hq : ∀ a, 2 ≤ q a) (Sz : Finset ℕ) (S : Fin r → Finset ℕ) (k : ℕ)
    (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (jstar : Fin (mixedPositions Sz S).card)
    (hjS : ccharEnum (mixedPositions Sz S) jstar ∈ Sz)
    (hS1 : P.natDegree = 1 → ∀ j ∈ mixedZc Sz S, j = jstar)
    (m₁ : ℕ) (hm₁ : 1 ≤ m₁) {ε : ℝ} (hε : 0 < ε) (hεE : ε ≤ costsEps0 P.natDegree)
    {κ κ' L₀ : ℝ}
    (hgb : ∀ (ε N : ℝ), ((1 : ℕ) : ℝ) + 1 < costlQ ε N → 4 ≤ costlH ε →
      ∀ {sh : COstLShape} (pp : COstSPoly sh), sh.s = P.natDegree → ∀ (Jt R : ℕ), 16 ≤ R →
      (R : ℝ) ≤ 2 * costlQ ε N ^ (5 : ℕ) → ∀ L : ℕ, L₀ ≤ L → ∀ A₀ : ℤ,
      (∀ i j (z : ℤ), A₀ ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z) →
      ∀ Λ : ℝ, (∀ i, |(pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| ≤ Λ) →
      (R : ℝ) * Λ ≤ 4 * costlQ ε N ^ (costlH ε + 1) *
        (L : ℝ) ^ (-(mixedsZeta1 r P.natDegree / 2)) →
      (((1 : ℕ) : ℝ) + 1) ^ 2 * costlQ ε N ^ Jt * R * pp.Bp ≤
        (L : ℝ) ^ ((P.natDegree : ℝ) - mixedsZeta1 r P.natDegree / 2) →
      (((range L).filter (fun n : ℕ => costsGridBad mixedZeckA pp ε N R Jt (A₀ + n))).card : ℝ) ≤
        (sh.ng * sh.nS * costlUpperCount sh ε : ℕ) *
          (costsCA 1 * ((((1 : ℕ) : ℝ) + 1) * costlQ ε N) * (L / R + R * (L : ℝ) ^ (1 - κ))))
    (hκ' : κ' ≤ κ) (hκ'0 : 0 < κ') (hκ'1 : κ' ≤ 1 / 2)
    (h7 : 7 * (mixedsZeta1 r P.natDegree * ε) ≤ κ')
    {C Y₀b Ca JS : ℝ}
    (hbox : mixedsBoxI r P.natDegree hP1 q hq (csmp4Bp P) Ca JS ε (mixedsZeta1 r P.natDegree) C
      Y₀b)
    (hC : 0 ≤ C) {x₀ CR : ℝ} (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca)
    (hx₀ : 0 ≤ x₀)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (hJS1 : 1 ≤ JS) (hjjJ : ∀ j, (ccharEnum (mixedPositions Sz S) j : ℝ) ≤ JS)
    {X Y : ℝ} (hXY : X = m₁ * Y) (hY1 : 1 ≤ Y)
    (hms : (m₁ : ℝ) ^ P.natDegree ≤ (Y ^ mixedsZeta1 r P.natDegree) ^ (1 / 1000 : ℝ))
    (hYb : Y₀b ≤ Y)
    (eQ : (((1 : ℕ) : ℝ) + 2) * Y ^ (0 : ℝ) ≤ Y ^ (mixedsZeta1 r P.natDegree * ε))
    (eL₀ : L₀ * Y ^ (0 : ℝ) ≤ Y ^ (1 - costsCut P.natDegree))
    (ex₀ : 2 * (x₀ + JS + 2) * Y ^ (0 : ℝ) ≤ Y ^ (1 : ℝ))
    (eup : Ca * Y ^ (mixedsZeta1 r P.natDegree * (5 * ε + 1 / 1000)) ≤
      Y ^ (mixedsZeta1 r P.natDegree / 2))
    (elow : 2 * (((1 : ℕ) : ℝ) + 1) ^ 2 * csmp4Bp P *
        Y ^ (mixedsZeta1 r P.natDegree * (5 * ε + 1 / 1000) + P.natDegree - 1 / 100) ≤
      Y ^ ((1 - costsCut P.natDegree) * (P.natDegree - mixedsZeta1 r P.natDegree / 2)))
    (eZ : (1 + csmp4Bp P) * Y ^ (2 * csmp3Tau P.natDegree + 2 * mixedsZeta1 r P.natDegree +
      2 * r * mixedsZeta1 r P.natDegree) ≤ Y ^ (1 : ℝ))
    (eT : 2 * Y ^ (mixedsZeta1 r P.natDegree / 10) ≤ Y ^ mixedsZeta1 r P.natDegree)
    (eqq : (∑ a, (q a : ℝ)) * Y ^ (0 : ℝ) ≤ Y ^ (mixedsZeta1 r P.natDegree * (ε / 2)))
    (eV : (CR * 5 ^ P.natDegree + 1) * Y ^ (mixedsZeta1 r P.natDegree / 1000 + P.natDegree) ≤
      Y ^ (mixedsZeta1 r P.natDegree * mixedsLstar r P.natDegree))
    (J : Finset ℕ) (Anat L : ℕ) (hAY : Y ≤ Anat) (hLY : (L : ℝ) ≤ Y)
    (hAL : (Anat : ℝ) + L ≤ 2 * Y + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hLlong : Y ^ (1 - costsCut P.natDegree) ≤ L) :
    MixedCharLocalRepZ
      (mixedsSh P.natDegree hP1 1 (Or.inl rfl) (mixedPositions Sz S).card (mixedZc Sz S) jstar r q)
      ε (Y ^ mixedsZeta1 r P.natDegree) k (θ (ccharEnum (mixedPositions Sz S) jstar)) Y
      (fun y => mixedPhase P q Sz S θ α Q₀ (m₁ * y)) J
      ((C + costsCGB 1 (mixedPositions Sz S).card
          (costlM (mixedsLstar r P.natDegree) ε - costlH ε) +
        costsCTC 1 (mixedPositions Sz S).card (csmp4Bp P) P.natDegree CR + 1) *
          Y ^ (-(mixedsZeta1 r P.natDegree * ε))) := by
  -- notation
  set s := P.natDegree with hs_def
  set ζ := mixedsZeta1 r s with hζ_def
  set τ := csmp3Tau s with hτ_def
  set c' := costsCut s with hc'_def
  set Lstar := mixedsLstar r s with hLstar_def
  set N : ℝ := Y ^ ζ with hN_def
  set Q : ℝ := costlQ ε N with hQ_def
  set H := costlH ε with hH_def
  set M := costlM Lstar ε with hM_def
  have hm₁0 : (m₁ : ℤ) ≠ 0 := by exact_mod_cast (show m₁ ≠ 0 by omega)
  set pp := costsPP P hP1 hlead (mixedPositions Sz S) 1 (Or.inl rfl) jstar
    (min (1 / 10) (costsKappa s / 8)) Lstar 1 20
    (mixeds_upsilon s hP1) (mixedsLstar_gt r s) (fun _ => 0) (fun _ => (m₁ : ℤ))
    (fun _ => hm₁0) with hpp
  -- basic facts
  have hζ0 : 0 < ζ := mixedsZeta1_pos r s
  obtain ⟨hζKw, hζτ⟩ := mixeds_zeta_facts r s
  have hτ1 : τ ≤ 1 / 200 := csmp3Tau_le hP1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hε1 : ε ≤ 1 / 100000 := hεE.trans (min_le_left _ _)
  have hε1' : ε ≤ 1 := by linarith
  have hY0 : 0 < Y := by linarith only [hY1]
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 hζ0.le
  have hN0 : 0 < N := by linarith
  have hQY : Q = Y ^ (ζ * ε) := by rw [hQ_def, costlQ, hN_def, ← Real.rpow_mul hY0.le]
  rw [Real.rpow_zero, mul_one] at eQ eL₀ ex₀ eqq
  rw [Real.rpow_one] at ex₀ eZ
  have hA0 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.cast_nonneg 1
  have hQA : ((1 : ℕ) : ℝ) + 1 < Q := by rw [hQY]; linarith
  have hQ2 : 2 ≤ Q := by rw [hQY]; push_cast at eQ; linarith
  have hQ1 : 1 < Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hN1' : 1 < N := by
    by_contra h
    push Not at h
    have hQle : Q ≤ 1 := by
      rw [hQ_def, costlQ]
      exact Real.rpow_le_one hN0.le h hε.le
    linarith
  have hH1ε : 1 / ε ≤ H := Nat.le_ceil _
  have hH4 : 4 ≤ H := by
    have : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    exact_mod_cast this.trans hH1ε
  have hεM : Lstar ≤ ε * M := by
    have h := Nat.le_ceil (Lstar / ε)
    have : ε * (Lstar / ε) ≤ ε * M := mul_le_mul_of_nonneg_left h hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hLs : 2 * (s : ℝ) ≤ Lstar * ζ := by
    have := mixedsLstar_zeta r s; linarith
  -- the ordinary bases
  have hqN : ∀ a, (q a : ℝ) ≤ N ^ (ε / 2) := by
    intro a
    have h1 : (q a : ℝ) ≤ ∑ b, (q b : ℝ) :=
      Finset.single_le_sum (fun b _ => Nat.cast_nonneg (q b)) (Finset.mem_univ a)
    have h2 : N ^ (ε / 2) = Y ^ (ζ * (ε / 2)) := by rw [hN_def, ← Real.rpow_mul hY0.le]
    rw [h2]; linarith
  have hLs1 : (1 : ℝ) ≤ Lstar := by have := mixedsLstar_ge r s; linarith
  have hord : ∀ a, 1 ≤ mixedsOW (q a) ε N ∧ 2 ≤ mixedsOQ (q a) ε N ∧
      N ≤ (mixedsOQ (q a) ε N : ℝ) ^ mixedsOH (q a) ε N ∧
      mixedsOH (q a) ε N ≤ mixedsOM (q a) Lstar ε N ∧
      N ^ Lstar ≤ (mixedsOQ (q a) ε N : ℝ) ^ mixedsOM (q a) Lstar ε N ∧
      (mixedsOQ (q a) ε N : ℝ) ^ mixedsOH (q a) ε N ≤ N ^ 2 := fun a =>
    mixeds_ord_facts (hq a) hε hε1' hN1' (hqN a) hLs1
  set D₀ := mixedsD0 q ε N with hD₀_def
  have hD₀1 : 1 ≤ D₀ := mixedsD0_pos hq ε N
  have hD₀N : (D₀ : ℝ) ≤ N ^ (2 * r) := mixeds_D0_le hq hε hε1' hN1' hqN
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
  -- the shapes and the frame
  have hL3 : 3 ≤ (mixedsShF s hP1 1 (Or.inl rfl) (mixedPositions Sz S).card jstar r).Lstar := mixedsLstar_ge r s
  have hne : 0 < costlUpperCount (mixedsShF s hP1 1 (Or.inl rfl) (mixedPositions Sz S).card jstar r) ε :=
    mixeds_upperCount_pos _ hε hε1' hL3
  have hfr := mixeds_frameOK_cs hP1 (Or.inl rfl) jstar q hq hε hε1' hN1' hqN hne
  -- the box
  have hA₀ : Y / 2 ≤ ((Anat : ℤ) : ℝ) := by push_cast; linarith
  have hL1 : (1 : ℝ) ≤ L := by
    refine le_trans ?_ hLlong
    exact Real.one_le_rpow hY1 (by have := costsCut_le s; linarith)
  have hLK : N ^ ((mixedK r s : ℝ) ^ 11) ≤ L := by
    rw [hNp]
    refine le_trans (hYp _ _ ?_) hLlong
    have := mixeds_zetaK hζ0 (le_refl ζ)
    have hKK : ((mixedK r s : ℝ)) ^ 11 ≤ ((mixedK r s + 2 * r : ℕ) : ℝ) ^ 11 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast (show mixedK r s ≤ mixedK r s + 2 * r by omega)) 11
    have := costsCut_le s
    nlinarith
  have hmms : ∀ i, |(pp.mm i : ℝ)| ^ s ≤ N ^ (1 / 1000 : ℝ) := fun i => by
    show |((m₁ : ℤ) : ℝ)| ^ s ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact hms
  obtain ⟨bad, -, htr, hYnn, hw, hHyp⟩ := hbox Y hYb (mixedPositions Sz S).card (mixedZc Sz S) jstar hS1 pp rfl
    (fun l hl => hCa l hl) hjjJ (csmp4_ccharEnum_injective (mixedPositions Sz S))
    (fun i => by show (1 : ℤ) ≤ m₁; exact_mod_cast hm₁) hmms (Anat : ℤ) L hA₀ hLK hLY
  -- the window `J_t`
  set UC := costlUpperCount (mixedsShF s hP1 1 (Or.inl rfl) (mixedPositions Sz S).card jstar r) ε with hUC_def
  have hHMle : H ≤ M := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hε.le)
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
  have hεH2 : ε * H ≤ 2 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ε by positivity)
    have : ε * H < ε * (1 / ε + 1) := mul_lt_mul_of_pos_left h hε
    rw [mul_add, mul_one_div_cancel hε.ne', mul_one] at this
    linarith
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
  -- the values are below `N^{L_*}`
  have hval : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z → (z : ℝ) ≤ 4 * Y →
      ((costsVN pp i j z : ℕ) : ℝ) < N ^ Lstar := by
    intro i j z hz hz4
    have hmi : (pp.mm i : ℝ) = m₁ := by show ((m₁ : ℤ) : ℝ) = m₁; push_cast; rfl
    have hx1 : 1 ≤ (pp.mm i : ℝ) * z + pp.jj j := hY1.trans (hpos i j z hz).1
    have hVR : costsVR pp i j (z : ℝ) =
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) ((pp.mm i : ℝ) * z + pp.jj j) := by
      unfold costsVR
      show _ + (((0 : ℕ) : ℝ)) = _
      rw [Nat.cast_zero, add_zero]
      rfl
    have hx5 : (pp.mm i : ℝ) * z + pp.jj j ≤ 5 * X := by
      rw [hmi, hXY]
      have hjj : (pp.jj j : ℝ) ≤ JS := hjjJ j
      have := mul_le_mul_of_nonneg_left hz4 (show (0 : ℝ) ≤ m₁ by positivity)
      have h5 : Y ≤ (m₁ : ℝ) * Y := by nlinarith
      linarith only [this, hjj, hJSY, h5, hY0]
    have hP := hCR _ hx1
    rw [hVN i j z hz, hVR]
    have hpow : ((pp.mm i : ℝ) * z + pp.jj j) ^ s ≤ (5 * X) ^ s :=
      pow_le_pow_left₀ (by linarith) hx5 s
    have hNL : N ^ Lstar = Y ^ (ζ * Lstar) := hNp Lstar
    have hYpos : 0 < Y ^ (ζ / 1000 + s) := by positivity
    calc csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) ((pp.mm i : ℝ) * z + pp.jj j)
        ≤ CR * ((pp.mm i : ℝ) * z + pp.jj j) ^ s := (le_abs_self _).trans hP
      _ ≤ CR * (5 * X) ^ s := mul_le_mul_of_nonneg_left hpow hCR0
      _ = CR * 5 ^ s * X ^ s := by rw [mul_pow]; ring
      _ ≤ CR * 5 ^ s * Y ^ (ζ / 1000 + s) := mul_le_mul_of_nonneg_left hXs (by positivity)
      _ < (CR * 5 ^ s + 1) * Y ^ (ζ / 1000 + s) := by nlinarith
      _ ≤ Y ^ (ζ * Lstar) := eV
      _ = N ^ Lstar := hNL.symm
  -- the summands
  set G : ℕ → ℂ := fun y => mixedPhase P q Sz S θ α Q₀ (m₁ * y) with hG_def
  have hGn : ∀ n, ‖G n‖ ≤ 1 := fun n => by
    simp only [hG_def, mixedPhase]; rw [eR_eq_e, GelfondSarnak.norm_e]
  have hGact : ∀ n < L, G ((Anat : ℤ) + n).toNat =
      mixedsAct pp q Sz S θ α Q₀ ((Anat : ℤ) + n) := by
    intro n _
    rw [mixeds_act_prod, mixeds_act_one (sh := mixedsShF s hP1 1 (Or.inl rfl) (mixedPositions Sz S).card jstar r) rfl]
    have hzr : Y ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by
      push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [this, hAY]
    have hmz : x₀ ≤ (((m₁ : ℤ)) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by
      have h0 : (0 : ℝ) ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by linarith only [hzr, hY0]
      have : (((Anat : ℤ) + n : ℤ) : ℝ) ≤ (((m₁ : ℤ)) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by
        rw [Int.cast_natCast]; nlinarith
      linarith only [this, hzr, hx₀Y]
    have h := mixeds_copy hPI hP1 hlead q Sz S (Or.inl rfl) jstar (mixeds_upsilon s hP1)
      (mixedsLstar_gt r s) (sB := 1) (C₁ := 20) θ α Q₀ (fun _ => (m₁ : ℤ)) (fun _ => hm₁0)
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
  have hΛ : ∀ i, |(pp.cf s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ s| ≤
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
  have hlow := costs_low_bound (s := s) (Ap := (((1 : ℕ) : ℝ) + 1) ^ 2)
    (Bp := (csmp4Bp P : ℝ))
    hY1 hLlong (by have := costsCut_le s; linarith only [this]) (by linarith only [hζ1, hs1])
    (Nat.cast_nonneg R) (by rw [← hQY]; exact hR2) (by positivity) hQJ hT2 (by positivity)
    (by positivity) elow
  have hup' : (R : ℝ) * (Ca * N ^ (1 / 1000 : ℝ)) ≤ 4 * Q ^ (H + 1) * (L : ℝ) ^ (-(ζ / 2)) := by
    rw [hQY]; exact hup
  have hGB := hgb ε N hQA hH4 pp rfl Jt R hR16 hR2 L hLL₀ (Anat : ℤ) hVN _ hΛ hup' hlow
  have hGBerr := costs_gb_err (A := 1)
    (B := ((1 * (mixedPositions Sz S).card * UC : ℕ) : ℝ)) hY1 hL1 hLY hQY
    (by positivity : 0 < ζ * ε) hR5 hR2 hκ' hκ'0 hκ'1 h7 (Nat.cast_nonneg _)
  -- the high words
  set U := ⌊Y ^ (2 * τ)⌋₊ with hU_def
  set Zc := ⌊N ^ 2⌋₊ + pp.Bp * U * costlT ε N with hZc_def
  set Z := ⌊N ^ 2⌋₊ + pp.Bp * D₀ * U * costlT ε N with hZ_def
  obtain ⟨hZb, -⟩ := costs_Z_bound (csmp4Bp P) hY1 hζ0 hε hε1 (csmp3Tau_pos s).le eT
  have hZb' : (Zc : ℝ) ≤ (1 + (csmp4Bp P : ℝ)) * Y ^ (2 * τ + 2 * ζ) := hZb
  have hZZc : (Z : ℝ) ≤ (D₀ : ℝ) * Zc := by
    have hD1 : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD₀1
    simp only [hZ_def, hZc_def]
    push_cast
    have h0 : (0 : ℝ) ≤ (⌊N ^ 2⌋₊ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hD₀Y : (D₀ : ℝ) ≤ Y ^ (2 * r * ζ) := by
    refine hD₀N.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, hNp]; congr 1; push_cast; ring
  have hZY : (Z : ℝ) ≤ Y := by
    refine hZZc.trans ?_
    calc (D₀ : ℝ) * Zc ≤ Y ^ (2 * r * ζ) * ((1 + (csmp4Bp P : ℝ)) * Y ^ (2 * τ + 2 * ζ)) :=
          mul_le_mul hD₀Y hZb' (Nat.cast_nonneg _) (by positivity)
      _ = (1 + (csmp4Bp P : ℝ)) * Y ^ (2 * τ + 2 * ζ + 2 * r * ζ) := by
          rw [show 2 * τ + 2 * ζ + 2 * r * ζ = (2 * τ + 2 * ζ) + 2 * r * ζ by ring,
            Real.rpow_add hY0 (2 * τ + 2 * ζ) (2 * r * ζ)]; ring
      _ ≤ Y := eZ
  set Lp := costlh mixedZeckA ε N Jt with hLp_def
  have hJt1 : 1 ≤ Jt := by omega
  obtain ⟨hqLp, hLp1⟩ := costs_q_high mixedZeckA_bounded hQ1 hJt1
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
  have hTCc := costs_termchange_card mixedZeckA_bounded pp (Anat : ℤ) L Lp Z hLp1 hmono Dmax hD
  have hDm : (Dmax : ℝ) ≤ (2 * CR * 5 ^ s) * X ^ s := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_); rw [mul_pow]; ring
  have hq1 : (COst.q mixedZeckA Lp : ℝ) ≤ (((1 : ℕ) : ℝ) + 1) * COst.q mixedZeckA (Lp - 1) := by
    have := cost_q_succ_le mixedZeckA_bounded (Lp - 1)
    rw [Nat.sub_add_cancel hLp1] at this
    exact_mod_cast this
  have hDb := costs_D_bound (Dm := (Dmax : ℝ)) (q0 := (COst.q mixedZeckA (Lp - 1) : ℝ))
    (q1 := (COst.q mixedZeckA Lp : ℝ))
    (Q := Q) (QJ := Q ^ Jt) (Tst := Tstar) (Xs := X ^ s) (Y := Y) (CR5 := 2 * CR * 5 ^ s)
    (A := ((1 : ℕ) : ℝ)) hA0 (by positivity) hqLp hq1 hTQJ rfl hY1 hQ1.le hDm (by positivity)
  have hD' : (((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) + 1 ≤
      (2 * CR * 5 ^ s * (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 2) * Y ^ (ζ * ε) *
        Y ^ (1 / 100 : ℝ) := by
    have h1 : (((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) ≤
        ((Dmax : ℝ) + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := Dmax + COst.q mixedZeckA Lp) (n := COst.q mixedZeckA (Lp - 1))
      push_cast at this; exact this
    have hQY1 : 1 ≤ Q * Y ^ (1 / 100 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hQ1.le (Real.one_le_rpow hY1 (by norm_num))
    rw [← hQY]
    calc (((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) + 1
        ≤ (2 * CR * 5 ^ s * (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 1) * Q * Y ^ (1 / 100 : ℝ) +
          Q * Y ^ (1 / 100 : ℝ) := by linarith only [h1, hDb, hQY1]
      _ = (2 * CR * 5 ^ s * (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 2) * Q *
          Y ^ (1 / 100 : ℝ) := by ring
  have hW : ∀ y u, mixedsWI s N D₀ y u ≤ N ^ (mixedK r s : ℝ) := fun y u =>
    mixedsW_le (g := 1) (by norm_num) r s {s} le_rfl hN1 D₀ _ _ (y : ℝ) u
  set Dd := (((Dmax + COst.q mixedZeckA Lp) / COst.q mixedZeckA (Lp - 1) : ℕ) : ℝ) + 1 with hDd
  have hTCerr := costs_tc_err (W := N ^ (mixedK r s : ℝ) * D₀)
    (TC := ((1 * (mixedPositions Sz S).card : ℕ) : ℝ) * ((Zc : ℝ) * Dd))
    (Z := (Zc : ℝ)) (D := Dd) (nS := ((1 * (mixedPositions Sz S).card : ℕ) : ℝ)) (Bp := (csmp4Bp P : ℝ))
    (cD := 2 * CR * 5 ^ s * (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 2) (ζ := ζ) (ε := ε) (τ := τ)
    (Kw := ((mixedK r s + 2 * r : ℕ) : ℝ)) hY1 hζ0 (by linarith only [hε1]) hζKw hτ1
    (by
      calc N ^ (mixedK r s : ℝ) * D₀ ≤ Y ^ (ζ * (mixedK r s : ℝ)) * Y ^ (2 * r * ζ) :=
            mul_le_mul (le_of_eq (hNp _)) hD₀Y (Nat.cast_nonneg _) (by positivity)
        _ = Y ^ (ζ * ((mixedK r s + 2 * r : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hY0]; congr 1; push_cast; ring)
    (by positivity) le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _) hZb'
    (by positivity) hD' (Nat.cast_nonneg _) (by positivity)
  have hTCle : (((Finset.range L).filter (fun n : ℕ => costsTermChange mixedZeckA pp
      (costlh mixedZeckA ε N Jt) Z ((Anat : ℤ) + n))).card : ℝ) ≤
      (D₀ : ℝ) * (((1 * (mixedPositions Sz S).card : ℕ) : ℝ) * ((Zc : ℝ) * Dd)) := by
    refine hTCc.trans ?_
    have h1 : ((mixedsShF s hP1 1 (Or.inl rfl) (mixedPositions Sz S).card jstar r).ng *
        (mixedsShF s hP1 1 (Or.inl rfl) (mixedPositions Sz S).card jstar r).nS : ℕ) = 1 * (mixedPositions Sz S).card := rfl
    rw [h1]
    have h0 : (0 : ℝ) ≤ ((1 * (mixedPositions Sz S).card : ℕ) : ℝ) := Nat.cast_nonneg _
    have hDd0 : 0 ≤ Dd := by positivity
    calc ((1 * (mixedPositions Sz S).card : ℕ) : ℝ) * ((Z : ℝ) * Dd) ≤ ((1 * (mixedPositions Sz S).card : ℕ) : ℝ) * ((D₀ * Zc) * Dd) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZZc hDd0) h0
      _ = (D₀ : ℝ) * (((1 * (mixedPositions Sz S).card : ℕ) : ℝ) * ((Zc : ℝ) * Dd)) := by ring
  -- the representation
  have hzc : ∀ j, j ∈ insert jstar (mixedZc Sz S) ↔ pp.jj j ∈ Sz := by
    intro j
    simp only [Finset.mem_insert, mixedZc, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · rw [h]; exact hjS
      · exact h
    · intro h; exact Or.inr h
  have hWo : ∀ a, 1 ≤ mixedsOW (q a) ε N := fun a => (hord a).1
  have hHM : ∀ a, mixedsOH (q a) ε N ≤ mixedsOM (q a) (mixedsLstar r s) ε N := fun a =>
    (hord a).2.2.2.1
  have hlt : ∀ n < L, ∀ i j a, ((costsVN pp i j ((Anat : ℤ) + n) : ℕ) : ℤ) <
      ((mixedsOQ (q a) ε N : ℕ) : ℤ) ^ mixedsOM (q a) (mixedsLstar r s) ε N := by
    intro n hn i j a
    have h4 : ((((Anat : ℤ) + n : ℤ)) : ℝ) ≤ 4 * Y := by
      push_cast
      have : (n : ℝ) ≤ L := by exact_mod_cast hn.le
      linarith only [this, hAL, hY1]
    have h1 := hval i j ((Anat : ℤ) + n) (by omega) h4
    have h2 := (hord a).2.2.2.2.1
    have h3 : ((costsVN pp i j ((Anat : ℤ) + n) : ℕ) : ℝ) <
        ((mixedsOQ (q a) ε N : ℝ)) ^ mixedsOM (q a) Lstar ε N := lt_of_lt_of_le h1 h2
    exact_mod_cast h3
  have hrep0 := mixeds_box_rep (k := k) q pp Sz S θ α hzc hq hWo hHM hQA (by omega) hHJ hJM hne
    hfr hY0.le Q₀ hQ₀ (Anat : ℤ) (Int.natCast_nonneg _) L bad U (mixedsWI s N D₀) hw hW
    (hHyp hne) htr hRpos hVN hlt G hGn hGact
  have hrep := mixeds_rep_insert hrep0 hsub hY0 hGn
  refine mixeds_rep_mono hrep ?_
  obtain ⟨hsm1, hsm2⟩ := costs_small_pows hY1 hζ0 hζ1 hε (by linarith only [hε1])
  have hCGB : costsCGB 1 (mixedPositions Sz S).card (costlM Lstar ε - costlH ε) =
      6 * ((1 * (mixedPositions Sz S).card * UC : ℕ) : ℝ) * costsCA 1 * (((1 : ℕ) : ℝ) + 1) := rfl
  have hCTC : costsCTC 1 (mixedPositions Sz S).card (csmp4Bp P) s CR = ((1 * (mixedPositions Sz S).card : ℕ) : ℝ) *
      (1 + (csmp4Bp P : ℝ)) * (2 * CR * 5 ^ s * (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 2) := by
    unfold costsCTC; push_cast; ring
  have hCN : C * N ^ (-2 : ℝ) ≤ C * Y ^ (-(ζ * ε)) := mul_le_mul_of_nonneg_left hsm1 hC
  have hfin : (C + costsCGB 1 (mixedPositions Sz S).card (costlM Lstar ε - costlH ε) +
      costsCTC 1 (mixedPositions Sz S).card (csmp4Bp P) s CR + 1) * Y ^ (-(ζ * ε)) =
      C * Y ^ (-(ζ * ε)) +
      6 * ((1 * (mixedPositions Sz S).card * UC : ℕ) : ℝ) * costsCA 1 * (((1 : ℕ) : ℝ) + 1) * Y ^ (-(ζ * ε)) +
      ((1 * (mixedPositions Sz S).card : ℕ) : ℝ) * (1 + (csmp4Bp P : ℝ)) *
        (2 * CR * 5 ^ s * (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 2) * Y ^ (-(ζ * ε)) +
      Y ^ (-(ζ * ε)) := by
    rw [hCGB, hCTC]; ring
  rw [hfin]
  have hGB' : (((Finset.range L).filter (fun n : ℕ => costsGridBad mixedZeckA pp ε N
      ⌈costlQ ε N ^ (5 : ℕ)⌉₊ Jt ((Anat : ℤ) + n))).card : ℝ) ≤
      ((1 * (mixedPositions Sz S).card * UC : ℕ) : ℝ) * (costsCA 1 * ((((1 : ℕ) : ℝ) + 1) * Q) *
        ((L : ℝ) / R + R * (L : ℝ) ^ (1 - κ))) := hGB
  have e1 : 2 * (((Finset.range L).filter (fun n : ℕ => costsGridBad mixedZeckA pp ε N
      ⌈costlQ ε N ^ (5 : ℕ)⌉₊ Jt ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      6 * ((1 * (mixedPositions Sz S).card * UC : ℕ) : ℝ) * costsCA 1 * (((1 : ℕ) : ℝ) + 1) * Y ^ (-(ζ * ε)) := by
    refine le_trans ?_ hGBerr
    gcongr
  have hWN0 : 0 ≤ N ^ (mixedK r s : ℝ) := by positivity
  have e2 : N ^ (mixedK r s : ℝ) * (((Finset.range L).filter (fun n : ℕ =>
      costsTermChange mixedZeckA pp (costlh mixedZeckA ε N Jt)
        (⌊N ^ 2⌋₊ + pp.Bp * mixedsD0 q ε N * U * costlT ε N) ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      ((1 * (mixedPositions Sz S).card : ℕ) : ℝ) * (1 + (csmp4Bp P : ℝ)) *
        (2 * CR * 5 ^ s * (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 2) * Y ^ (-(ζ * ε)) := by
    refine le_trans ?_ hTCerr
    rw [div_le_div_iff_of_pos_right hY0]
    calc N ^ (mixedK r s : ℝ) * (((Finset.range L).filter (fun n : ℕ =>
          costsTermChange mixedZeckA pp (costlh mixedZeckA ε N Jt) Z ((Anat : ℤ) + n))).card : ℝ)
        ≤ N ^ (mixedK r s : ℝ) * ((D₀ : ℝ) * (((1 * (mixedPositions Sz S).card : ℕ) : ℝ) * ((Zc : ℝ) * Dd))) :=
          mul_le_mul_of_nonneg_left hTCle hWN0
      _ = N ^ (mixedK r s : ℝ) * D₀ * (((1 * (mixedPositions Sz S).card : ℕ) : ℝ) * ((Zc : ℝ) * Dd)) := by ring
  have e3 : ((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℝ) / Y ≤
      Y ^ (-(ζ * ε)) := by
    refine le_trans ?_ hsm2
    gcongr
    exact_mod_cast hdiff
  linarith only [hCN, e1, e2, e3]

end GelfondSarnak.LocalLaws
