import GelfondSarnak.LocalLaws.MixedLargeSIIEv

/-!
# Case Z, Type II: one retained pair

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Z, Type II: for a
multiplier pair `(m₁, m₂) ∈ [M, 2M)²` retained by the box of `mixedsII_box`, every summation
interval `J ⊆ [Y, 2Y)` admits the representation `MixedCharLocalRepZ` at `N = Y^ζ` with the
error `e(m₁, m₂) = C N^{-2} + O(Y^{-ζε}) + 1/Y + 2 Y^{-c'} + 2 #{grid-bad y}/Y`, independent of
`J` (`mixedsII_pair`): short intervals (`#J ≤ Y^{1-c'} + 1`) carry the empty data measure
(`mixeds_rep_empty`), long ones are one long box (`mixedsII_long`).

Modelled on the retained-pair part of `PisotNumeration.COst.costs_typeII` (file
`PisotNumeration/COstSTypeIIm.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic Finset

open scoped ComplexConjugate

/-- `s = 1` forces `|S_z| = 1`, so the only Zeckendorf copy is `j_*`. -/
theorem mixedsII_zc_single {r : ℕ} (Sz : Finset ℕ) (S : Fin r → Finset ℕ)
    (jstar : Fin (mixedPositions Sz S).card) (hjs : ccharEnum (mixedPositions Sz S) jstar ∈ Sz)
    {s : ℕ} (hsz : 2 ≤ s ∨ Sz.card = 1) : s = 1 → ∀ j ∈ mixedZc Sz S, j = jstar := by
  intro hs1 j hj
  have hc : Sz.card = 1 := by
    rcases hsz with h | h
    · omega
    · exact h
  have hjm : ccharEnum (mixedPositions Sz S) j ∈ Sz := (Finset.mem_filter.mp hj).2
  have he := Finset.card_le_one.mp hc.le _ hjm _ hjs
  exact csmp4_ccharEnum_injective _ he

set_option maxHeartbeats 1600000 in
open Classical in
/-- Paper: `cllt:mixed-translation`, case Z, Type II: one retained multiplier pair; every
summation interval `J ⊆ [Y, 2Y)` has the local representation with an error independent
of `J`. -/
theorem mixedsII_pair (P : Polynomial ℚ) (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {r : ℕ} (q : Fin r → ℕ) (hq : ∀ a, 2 ≤ q a)
    (Sz : Finset ℕ) (S : Fin r → Finset ℕ) (k : ℕ) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ)
    (D : Polynomial ℝ) (hD : D.natDegree ≤ k) (jstar : Fin (mixedPositions Sz S).card)
    (hjs : ccharEnum (mixedPositions Sz S) jstar ∈ Sz) (M m₁ m₂ Yn : ℕ) (hM : 1 ≤ M)
    (hm₁ : M ≤ m₁ ∧ m₁ < 2 * M) (hm₂ : M ≤ m₂ ∧ m₂ < 2 * M)
    {ε ζ c' : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100000) (hζ0 : 0 < ζ)
    (hζKw : ζ * ((mixedK r P.natDegree : ℝ) + 2 * r + 3) ≤ csmp3Tau P.natDegree)
    (hζK : ζ * (mixedK r P.natDegree : ℝ) ^ 11 ≤ 1 / 200) (hc'1 : c' ≤ 1 / 200)
    (hY1 : 1 ≤ (Yn : ℝ))
    (hXL : ((M : ℝ) * Yn) ^ P.natDegree ≤ (Yn : ℝ) ^ (ζ * mixedsLstar r P.natDegree))
    {C x₀ CR JS : ℝ} (hC : 0 ≤ C) (hx₀ : 0 ≤ x₀)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (hRL : CR * (9 * ((M : ℝ) * Yn)) ^ P.natDegree <
      (Yn : ℝ) ^ (ζ * mixedsLstar r P.natDegree))
    (hJS1 : 1 ≤ JS) (hjjJ : ∀ j, (ccharEnum (mixedPositions Sz S) j : ℝ) ≤ JS)
    (hqN : ∀ a, (q a : ℝ) ≤ ((Yn : ℝ) ^ ζ) ^ (ε / 2))
    (eQ : (((1 : ℕ) : ℝ) + 2) * (Yn : ℝ) ^ (0 : ℝ) ≤ (Yn : ℝ) ^ (ζ * ε))
    (ex₀ : 2 * (x₀ + JS + 2) * (Yn : ℝ) ^ (0 : ℝ) ≤ (Yn : ℝ) ^ (1 : ℝ))
    (eZ : (1 + csmp4Bp P) * (Yn : ℝ) ^ (2 * csmp3Tau P.natDegree + 2 * ζ + (2 * r : ℝ) * ζ) ≤
      (Yn : ℝ) ^ (1 : ℝ))
    (eT : 2 * (Yn : ℝ) ^ (ζ / 10) ≤ (Yn : ℝ) ^ ζ)
    (hgood : ∀ pp : COstSPoly (mixedsShF P.natDegree hP1 2 (Or.inr rfl)
        (mixedPositions Sz S).card jstar r),
      pp.cf = csmp4A P → pp.Bp = csmp4Bp P → (∀ j, (pp.jj j : ℝ) ≤ JS) →
      Function.Injective pp.jj → (∀ i : Fin 2, pp.mm i = csmp2Mult (M : ℤ) (m₁ - M, m₂ - M) i) →
      ∀ (A₀ : ℤ) (L : ℕ), ((Yn : ℝ) ^ ζ) ^ ((mixedK r P.natDegree : ℝ) ^ 11) ≤ L →
        (L : ℝ) ≤ Yn →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
            (Yn : ℝ) * ((Yn : ℝ) ^ ζ) ^ (-(10 * (mixedK r P.natDegree : ℝ))) ∧
        (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
            ‖((Yn : ℝ) : ℂ)⁻¹ * intervalSum A₀ L F - ((Yn : ℝ) : ℂ)⁻¹ *
                ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
                  csampLocalMean ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊
                    ⌊((Yn : ℝ) ^ ζ) ^ 2⌋₊ (costlT ε ((Yn : ℝ) ^ ζ))
                    (pp.Bp * mixedsD0 q ε ((Yn : ℝ) ^ ζ))
                    (mixedsWII P.natDegree ((Yn : ℝ) ^ ζ) (mixedsD0 q ε ((Yn : ℝ) ^ ζ))
                      (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M)) (A₀ + n')) F
                    (A₀ + n')‖ ≤
              C * ((Yn : ℝ) ^ ζ) ^ (-2 : ℝ)) ∧
        ∃ (hY : 0 ≤ (Yn : ℝ))
          (hw : ∀ y u, 0 ≤ mixedsWII P.natDegree ((Yn : ℝ) ^ ζ) (mixedsD0 q ε ((Yn : ℝ) ^ ζ))
            (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M)) y u),
          ∀ hne, MixedLocalHypZ
            (mixedsSh P.natDegree hP1 2 (Or.inr rfl) (mixedPositions Sz S).card (mixedZc Sz S)
              jstar r q)
            (mixedsFr P.natDegree hP1 2 (Or.inr rfl) (mixedPositions Sz S).card jstar r q ε
              ((Yn : ℝ) ^ ζ) hne) ε ((Yn : ℝ) ^ ζ)
            (mixedsData mixedZeckA (mixedsPPost (mixedZc Sz S) q pp) (csmp3Jg A₀ L bad)
              ⌊(Yn : ℝ) ^ (2 * csmp3Tau P.natDegree)⌋₊ Yn hY
              (mixedsWII P.natDegree ((Yn : ℝ) ^ ζ) (mixedsD0 q ε ((Yn : ℝ) ^ ζ))
                (csmp2Mult (M : ℤ) (m₁ - M, m₂ - M))) hw
              (mixedsD0 q ε ((Yn : ℝ) ^ ζ)) (mixedsD0_pos hq ε ((Yn : ℝ) ^ ζ)))) :
    ∀ J : SummationInterval (Yn : ℝ),
      MixedCharLocalRepZ
        (mixedZShapeOf P.natDegree hP1 2 (Or.inr rfl) _ (mixedZc Sz S) jstar
          (mixedsCS r P.natDegree hP1 q))
        ε ((Yn : ℝ) ^ ζ) k (θ (ccharEnum (mixedPositions Sz S) jstar)) Yn
        (fun y => mixedPhase P q Sz S θ α D (m₁ * y) *
          conj (mixedPhase P q Sz S θ α D (m₂ * y))) J.indices
        (C * ((Yn : ℝ) ^ ζ) ^ (-2 : ℝ) +
          costsCTC2 1 (2 * (mixedPositions Sz S).card) (csmp4Bp P) P.natDegree CR *
            (Yn : ℝ) ^ (-(ζ * ε)) + 1 / Yn + 2 * (Yn : ℝ) ^ (-c') +
          2 * (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
            mixedsIIGB P hP1 hlead Sz S jstar ε ((Yn : ℝ) ^ ζ)
              ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊
              (costsJt2 ε ζ (mixedsLstar r P.natDegree) P.natDegree M Yn)
              ((m₁ * y : ℕ) : ℤ) ∨
            mixedsIIGB P hP1 hlead Sz S jstar ε ((Yn : ℝ) ^ ζ)
              ⌈costlQ ε ((Yn : ℝ) ^ ζ) ^ (5 : ℕ)⌉₊
              (costsJt2 ε ζ (mixedsLstar r P.natDegree) P.natDegree M Yn)
              ((m₂ * y : ℕ) : ℤ))).card : ℝ) / Yn) := by
  set Y : ℝ := (Yn : ℝ) with hYdef
  set N : ℝ := Y ^ ζ with hN_def
  set CTC2 := costsCTC2 1 (2 * (mixedPositions Sz S).card) (csmp4Bp P) P.natDegree CR
    with hCTC2_def
  intro J
  have hCTC2 : 0 ≤ CTC2 := by rw [hCTC2_def]; unfold costsCTC2; positivity
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 hζ0.le
  have hε1' : ε ≤ 1 := by linarith only [hε1]
  have hQ3 : 3 ≤ costlQ ε N := by
    have h := eQ
    rw [Real.rpow_zero, mul_one] at h
    have e : costlQ ε N = Y ^ (ζ * ε) := by
      rw [costlQ, hN_def, ← Real.rpow_mul hY0.le]
    rw [e]; push_cast at h; linarith only [h]
  have hQpos : 0 < costlQ ε N := by linarith only [hQ3]
  have hN1' : 1 < N := by
    by_contra h
    push Not at h
    have : costlQ ε N ≤ 1 := by
      rw [costlQ]
      exact Real.rpow_le_one (by linarith) h hε.le
    linarith
  have hG : ∀ n, ‖(fun y => mixedPhase P q Sz S θ α D (m₁ * y) *
      conj (mixedPhase P q Sz S θ α D (m₂ * y))) n‖ ≤ 1 := fun n => by
    show ‖mixedPhase P q Sz S θ α D (m₁ * n) * conj (mixedPhase P q Sz S θ α D (m₂ * n))‖ ≤ 1
    rw [norm_mul, Complex.norm_conj]
    have h1 : ‖mixedPhase P q Sz S θ α D (m₁ * n)‖ = 1 := by
      simp only [mixedPhase]; rw [eR_eq_e, GelfondSarnak.norm_e]
    have h2 : ‖mixedPhase P q Sz S θ α D (m₂ * n)‖ = 1 := by
      simp only [mixedPhase]; rw [eR_eq_e, GelfondSarnak.norm_e]
    rw [h1, h2]; norm_num
  set G12 : ℝ := (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
      mixedsIIGB P hP1 hlead Sz S jstar ε N ⌈costlQ ε N ^ (5 : ℕ)⌉₊
        (costsJt2 ε ζ (mixedsLstar r P.natDegree) P.natDegree M Yn) ((m₁ * y : ℕ) : ℤ) ∨
      mixedsIIGB P hP1 hlead Sz S jstar ε N ⌈costlQ ε N ^ (5 : ℕ)⌉₊
        (costsJt2 ε ζ (mixedsLstar r P.natDegree) P.natDegree M Yn)
        ((m₂ * y : ℕ) : ℤ))).card : ℝ) with hG12_def
  have hG120 : 0 ≤ G12 := Nat.cast_nonneg _
  -- the frame of the empty data
  have hne : 0 < costlUpperCount (mixedsShF P.natDegree hP1 2 (Or.inr rfl)
      (mixedPositions Sz S).card jstar r) ε :=
    mixeds_upperCount_pos _ hε hε1' (mixedsLstar_ge r P.natDegree)
  have hfr := mixedsII_frameOK r P.natDegree hP1 2 (Or.inr rfl) (mixedPositions Sz S).card
    jstar q hq hε hε1' hN1' hqN hne
  have hshort : ((J.indices).card : ℝ) ≤ Y ^ (1 - c') + 1 →
      MixedCharLocalRepZ
        (mixedZShapeOf P.natDegree hP1 2 (Or.inr rfl) _ (mixedZc Sz S) jstar
          (mixedsCS r P.natDegree hP1 q))
        ε N k (θ (ccharEnum (mixedPositions Sz S) jstar)) Yn
        (fun y => mixedPhase P q Sz S θ α D (m₁ * y) *
          conj (mixedPhase P q Sz S θ α D (m₂ * y))) J.indices
        (C * N ^ (-2 : ℝ) + CTC2 * Y ^ (-(ζ * ε)) + 1 / Y + 2 * Y ^ (-c') + 2 * G12 / Y) :=
      fun hcard => by
    have hyp0 := mixeds_hypZ_empty (mixedsSh P.natDegree hP1 2 (Or.inr rfl)
        (mixedPositions Sz S).card (mixedZc Sz S) jstar r q)
      (mixedsFr P.natDegree hP1 2 (Or.inr rfl) (mixedPositions Sz S).card jstar r q ε N hne)
      ε N (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
      (show (0 : ℝ) ≤ 20 by norm_num) hQpos
    refine mixeds_rep_mono (mixeds_rep_empty _ hfr hyp0 hY0 hG) ?_
    have e1 : (Y ^ (1 - c') + 1) / Y = Y ^ (-c') + 1 / Y := by
      rw [add_div, Real.rpow_sub hY0, Real.rpow_one, Real.rpow_neg hY0.le]
      field_simp
    have h1 : ((J.indices).card : ℝ) / Y ≤ (Y ^ (1 - c') + 1) / Y :=
      div_le_div_of_nonneg_right hcard hY0.le
    have h3 : 1 / Y ≤ Y ^ (-c') := by
      rw [one_div, ← Real.rpow_neg_one]
      exact csmp4_rpow_le_rpow_neg hY1 (by linarith only [hc'1])
    have h4 : 0 ≤ C * N ^ (-2 : ℝ) := mul_nonneg hC (by positivity)
    have h5 : 0 ≤ CTC2 * Y ^ (-(ζ * ε)) := mul_nonneg hCTC2 (by positivity)
    have h6 : 0 ≤ 1 / Y := by positivity
    have h7 : 0 ≤ 2 * G12 / Y := div_nonneg (mul_nonneg zero_le_two hG120) hY0.le
    linarith only [e1, h1, h3, h4, h5, h6, h7]
  by_cases hne' : J.indices.Nonempty
  swap
  · apply hshort
    rw [Finset.not_nonempty_iff_eq_empty.mp hne', Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Y ^ (1 - c') := Real.rpow_nonneg hY0.le _
    linarith only [this]
  obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ :=
    csmp4_Jbox J.indices J.orderConnected J.lower J.upper hne'
  by_cases hlong : Y ^ (1 - c') ≤ L
  swap
  · apply hshort
    have : ((J.indices).card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
    linarith only [this, not_le.mp hlong]
  have hLK : N ^ ((mixedK r P.natDegree : ℝ) ^ 11) ≤ L := by
    rw [hN_def, ← Real.rpow_mul hY0.le]
    refine le_trans (costs_rpow_le hY1 ?_) hlong
    linarith only [hζK, hc'1]
  obtain ⟨bad', -, htr, hYnn, hw, hyp⟩ := hgood
    (mixedsIIPP P hP1 hlead Sz S jstar M m₁ m₂ hM) rfl rfl hjjJ
    (csmp4_ccharEnum_injective _) (fun i => rfl) (Anat : ℤ) L hLK hLY
  have hJY : ∀ y ∈ J.indices, Yn ≤ y ∧ y < 2 * Yn := fun y hy => by
    have h1 : (Yn : ℝ) ≤ (y : ℝ) := J.lower y hy
    have h2 : (y : ℝ) < 2 * (Yn : ℝ) := J.upper y hy
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hrep := mixedsII_long mixedZeckA_bounded P hPI hP1 hlead q hq Sz S k θ α D hD jstar hjs
    M m₁ m₂ Yn hM hm₁.1 hm₂.1 hm₁.2 hm₂.2 hε hε1 hζ0 hζKw hY1 hXL hx₀ hRmono hCR0 hCR hRL hJS1
    hjjJ hqN eQ ex₀ eZ eT J.indices hJY Anat L hAY hAL hsub hdiff bad' htr hYnn hw hyp
  refine mixeds_rep_mono hrep ?_
  have h4 : 0 ≤ 2 * Y ^ (-c') := by positivity
  have hfin : C * N ^ (-2 : ℝ) + 2 * G12 / Y + CTC2 * Y ^ (-(ζ * ε)) + 1 / Y ≤
      C * N ^ (-2 : ℝ) + CTC2 * Y ^ (-(ζ * ε)) + 1 / Y + 2 * Y ^ (-c') + 2 * G12 / Y := by
    linarith only [h4]
  exact hfin

end GelfondSarnak.LocalLaws
