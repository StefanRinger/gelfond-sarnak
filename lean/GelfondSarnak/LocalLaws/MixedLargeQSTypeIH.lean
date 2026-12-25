import GelfondSarnak.LocalLaws.MixedLargeQSTypeIG

/-!
# Mixed character bounds, case Q, Type I: one interval

Paper, Appendix `pisot-laws.tex`, proof of `cllt:jointlarge`, case Q, Type I: given the scale
conditions at `N = Y^{ζ₁}` (`mixedQ_typeI_Nev`) and in `Y` (`mixedQ_typeI_Yev`), every
summation interval `J ⊆ [Y, 2Y)` admits the local representation of case Q with error
`mixedQCerrI · Y^{-mixedQcerrI}`.

* `mixedQ_typeI_boxY`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open Classical in
set_option maxHeartbeats 1600000 in
/-- Paper: proof of `cllt:jointlarge`, case Q, Type I: one summation interval at the scale
`Y` (short intervals: empty data measure; long ones: `mixedQ_typeI_long`). -/
theorem mixedQ_typeI_boxY {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) (k : ℕ) (hS : MixedQZSmoothStatement)
    {Ctr N₀tr : ℝ} (hCtr : 0 ≤ Ctr) (hTR : MixedQTransI P.natDegree Ctr N₀tr)
    {κ L₀ : ℝ} (hκ : 0 < κ) (hGB : MixedQGB P.natDegree (mixedQZeta1 P.natDegree) κ L₀)
    {N₀sm : ℝ} (hSM : MixedQSmB P.natDegree (mixedK 1 (P.natDegree + 1)) N₀sm)
    {N₀mr : ℝ} (hMR : MixedQMR P.natDegree N₀mr)
    {ε Csl N₀sl : ℝ} (hSL : MixedQSlI P hP1 q hq (mixedQCSq P.natDegree hP1 q hq) ε Csl N₀sl)
    {Ca x₀ CR : ℝ} (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca) (hx₀ : 0 ≤ x₀)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 20000) (hεs : ((P.natDegree : ℝ) + 2) * ε ≤ 1)
    (h12 : 12 * (mixedQZeta1 P.natDegree * ε) ≤ min κ (1 / 2))
    {Y : ℝ} (hY1 : 1 ≤ Y)
    (hFR : ∃ hne : Nonempty (MixedQLab 1
        (mixedQnO q P.natDegree (mixedQLstar P.natDegree) ε (Y ^ mixedQZeta1 P.natDegree))
        (mixedQnZ q P.natDegree (mixedQLstar P.natDegree) ε (Y ^ mixedQZeta1 P.natDegree))),
      MixedFrameOK (mixedQFrame 1 q P.natDegree (mixedQLstar P.natDegree) ε
          (Y ^ mixedQZeta1 P.natDegree) hne) (Y ^ mixedQZeta1 P.natDegree)
        (mixedQRadix q ε (Y ^ mixedQZeta1 P.natDegree) : ℝ) ε 0 (mixedQCA P.natDegree hP1 q hq)
        (1 / 2) (mixedQLstar P.natDegree + 1) ∧
      ∀ υ : ℝ, 0 ≤ υ → υ ≤ 1 / 10 → ∀ (b : (mixedQFrame 1 q P.natDegree (mixedQLstar P.natDegree)
          ε (Y ^ mixedQZeta1 P.natDegree) hne).L) (k : Fin 2 → ℤ),
        (∀ m, |(k m : ℝ)| ≤ (Y ^ mixedQZeta1 P.natDegree) ^ υ) →
        (mixedQR0 q P.natDegree ε (Y ^ mixedQZeta1 P.natDegree) : ℝ) ^ P.natDegree *
          |cupRow k ((mixedQFrame 1 q P.natDegree (mixedQLstar P.natDegree) ε
            (Y ^ mixedQZeta1 P.natDegree) hne).v b)| ≤
          (Y ^ mixedQZeta1 P.natDegree) ^ (-(6 / 10 : ℝ)))
    (hNf : MixedQScaleOK q ε (Y ^ mixedQZeta1 P.natDegree) ∧
      (2 : ℝ) < mixedQRadix q ε (Y ^ mixedQZeta1 P.natDegree) ∧
      2 * Csl ≤ (mixedQRadix q ε (Y ^ mixedQZeta1 P.natDegree) : ℝ) ^ 9 ∧
      (csmp4Bp P : ℝ) ≤ Y ^ mixedQZeta1 P.natDegree ∧
      2 * (csmp4Bp P : ℝ) ≤ (Y ^ mixedQZeta1 P.natDegree) ^ (24 / 100 : ℝ) ∧
      4 ≤ (Y ^ mixedQZeta1 P.natDegree) ^ (99 / 1000 : ℝ) ∧
      (Y ^ mixedQZeta1 P.natDegree) ^ (1 / 1000 : ℝ) + 1 ≤
        (Y ^ mixedQZeta1 P.natDegree) ^ (1 / 20 : ℝ) ∧
      (P.leadingCoeff : ℝ) ≤ (Y ^ mixedQZeta1 P.natDegree) ^ (1 / 2000 : ℝ) ∧
      ((P.natDegree : ℝ) + 1) ^ 4 * Ca * 48 ^ P.natDegree ≤ Y ^ mixedQZeta1 P.natDegree ∧
      8 * (csmp4Bp P : ℝ) * (csmp4A P P.natDegree : ℝ) ≤ Y ^ mixedQZeta1 P.natDegree ∧
      L₀ ≤ (Y ^ mixedQZeta1 P.natDegree) ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) ∧
      max (max N₀tr N₀sm) (max N₀mr N₀sl) ≤ Y ^ mixedQZeta1 P.natDegree)
    (hYf : 4 * Y ^ (mixedQZeta1 P.natDegree * ((mixedK 1 (P.natDegree + 1) : ℝ) +
        P.natDegree + 6 + (mixedK 1 (P.natDegree + 1) : ℝ) ^ 11)) ≤ Y ^ (1 / 4 : ℝ) ∧
      (CR * 2 ^ P.natDegree + 1) * Y ^ (4 * (P.natDegree : ℝ) / 3) ≤
        Y ^ (mixedQZeta1 P.natDegree * mixedQLstar P.natDegree) ∧
      8 * (csmp4Bp P : ℝ) * Y ^ (mixedQZeta1 P.natDegree * (1 / 2000 + 5 * ε) +
        P.natDegree - 1 / 100) ≤
        Y ^ ((1 - costsCut P.natDegree) * ((P.natDegree : ℝ) - mixedQZeta1 P.natDegree)) ∧
      x₀ ≤ Y)
    {X : ℝ} (m₁ : ℕ) (hm₁ : 1 ≤ m₁) (hXY : X = m₁ * Y) (hYX : Y ≤ X)
    (hX43 : X ≤ Y ^ (4 / 3 : ℝ))
    (ems : (m₁ : ℝ) ^ P.natDegree ≤ (Y ^ mixedQZeta1 P.natDegree) ^ (1 / 2000 : ℝ))
    (θ α : ℝ) (D : Polynomial ℝ) (hD : D.natDegree ≤ k)
    (Jf : Finset ℕ) (hJo : Set.OrdConnected (Jf : Set ℕ)) (hJl : ∀ n ∈ Jf, Y ≤ n)
    (hJu : ∀ n ∈ Jf, (n : ℝ) < 2 * Y) :
    MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl)
        (mixedQCSq P.natDegree hP1 q hq)) ε (Y ^ mixedQZeta1 P.natDegree) k α Y
      (mixedQGI P q θ α D m₁) Jf
      (mixedQCerrI P.natDegree q Ctr (mixedQLstar P.natDegree) ε (costsCA 1) CR *
        Y ^ (-mixedQcerrI P.natDegree ε κ)) := by
  obtain ⟨hne, hok, hroot⟩ := hFR
  obtain ⟨hsc, hQ2, eQ9, eB, eB24, e4, eM, elc, eCa, eBN, eL₀, hN0'⟩ := hNf
  obtain ⟨hev1, hev2, hev3, ex₀⟩ := hYf
  have hNtr : N₀tr ≤ Y ^ mixedQZeta1 P.natDegree :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN0'
  have hNsm : N₀sm ≤ Y ^ mixedQZeta1 P.natDegree :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN0'
  have hNmr : N₀mr ≤ Y ^ mixedQZeta1 P.natDegree :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0'
  have hNsl : N₀sl ≤ Y ^ mixedQZeta1 P.natDegree :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0'
  have hζ0 := mixedQZeta1_pos P.natDegree
  have hζ2 := mixedQZeta1_le P.natDegree
  obtain ⟨p1, -, p3, p4, -, -⟩ := mixedQ_typeI_params hP1 hε hε1
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ Y ^ mixedQZeta1 P.natDegree := Real.one_le_rpow hY1 hζ0.le
  have hQ1 : (1 : ℝ) ≤ mixedQRadix q ε (Y ^ mixedQZeta1 P.natDegree) := hsc.Q_gt.le
  have hQε : (mixedQRadix q ε (Y ^ mixedQZeta1 P.natDegree) : ℝ) ≤
      (Y ^ mixedQZeta1 P.natDegree) ^ ε := mixedQ_radix_le hq hε hN1
  have hQN : (mixedQRadix q ε (Y ^ mixedQZeta1 P.natDegree) : ℝ) ≤
      Y ^ mixedQZeta1 P.natDegree := by
    refine hQε.trans ?_
    calc (Y ^ mixedQZeta1 P.natDegree) ^ ε ≤ (Y ^ mixedQZeta1 P.natDegree) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = Y ^ mixedQZeta1 P.natDegree := Real.rpow_one _
  have hK0 : (0 : ℝ) ≤ mixedK 1 (P.natDegree + 1) := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ 2 * CR * 3 ^ P.natDegree := by positivity
  obtain ⟨eL, eNY, ebud, eZ, hT4⟩ := mixedQ_sizes_bud (P.natDegree : ℝ) hY1 rfl hζ0 p1
    (by linarith) (Nat.cast_nonneg _) hK0 (by positivity) hev1 hQN hQ1 hC0
  obtain ⟨eHJ, eJJ, ecov⟩ := mixedQ_sizes_win P.natDegree hY1 rfl hζ0 hYX hX43 hQN
    (by linarith) p3 p4.le hCR0 hev2
  have hlc0 : (0 : ℝ) ≤ P.leadingCoeff := by exact_mod_cast hlead.le
  obtain ⟨egb1, egb2⟩ := mixedQ_sizes_gb P.natDegree m₁ hY1 rfl hζ0 hXY hP1 hQ1 hQε hε
    (by linarith) hlc0 elc ems (Nat.cast_nonneg _) hev3
  -- the constants
  have hCA1 : 0 ≤ costsCA 1 := by unfold costsCA; positivity
  have hL0 : 0 ≤ mixedQLstar P.natDegree := by
    have := mixedQLstar_pos P.natDegree; have := mixedQLstar_ge5 P.natDegree; linarith
  have hc' := costsCut_le P.natDegree
  have hcc : mixedQcerrI P.natDegree ε κ ≤ costsCut P.natDegree := min_le_right _ _
  have hC2 : 2 ≤ mixedQCerrI P.natDegree q Ctr (mixedQLstar P.natDegree) ε (costsCA 1) CR := by
    unfold mixedQCerrI
    have : 0 ≤ 4 * (2 * mixedQLstar P.natDegree / ε + 1) * costsCA 1 * ((q : ℝ) ^ 4 + 2) := by
      positivity
    linarith
  have hshort : (Jf.card : ℝ) ≤ Y ^ (1 - costsCut P.natDegree) + 1 →
      MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl)
        (mixedQCSq P.natDegree hP1 q hq)) ε (Y ^ mixedQZeta1 P.natDegree) k α Y
      (mixedQGI P q θ α D m₁) Jf
      (mixedQCerrI P.natDegree q Ctr (mixedQLstar P.natDegree) ε (costsCA 1) CR *
        Y ^ (-mixedQcerrI P.natDegree ε κ)) := fun hcard =>
    mixedQ_typeI_short (mixedQFrame 1 q P.natDegree (mixedQLstar P.natDegree) ε
      (Y ^ mixedQZeta1 P.natDegree) hne) hok (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) ≤ 1 by norm_num) (by linarith) hY1
      (mixedQGI_norm P q θ α D m₁) hcc (by linarith) hC2 hcard
  by_cases hne' : Jf.Nonempty
  swap
  · apply hshort
    rw [Finset.not_nonempty_iff_eq_empty.mp hne', Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Y ^ (1 - costsCut P.natDegree) := Real.rpow_nonneg hY0.le _
    linarith
  obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ := csmp4_Jbox Jf hJo hJl hJu hne'
  by_cases hlong : Y ^ (1 - costsCut P.natDegree) ≤ L
  swap
  · apply hshort
    have : (Jf.card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
    linarith [not_le.mp hlong]
  have hLs : 3 * ((P.natDegree : ℝ) + 2) ≤ mixedQLstar P.natDegree := by
    have := mixedQLstar_ge P.natDegree; linarith
  have hηs : mixedQZeta1 P.natDegree ≤ P.natDegree := by
    have : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hP1
    linarith
  have hrep := mixedQ_typeI_long hP hP1 hlead hq k (mixedQUps_spec hP1)
    (mixedQCA_nonneg P.natDegree hP1 q hq) (mixedQLstar_pos P.natDegree) hLs hS hTR hζ0.le hηs
    hκ hGB hSM hMR hSL hCa hx₀ hRmono hCR0 hCR hε hε1 hεs hsc hQ2 θ α D hD m₁ hm₁ hXY hY1 hne
    hok (hroot (1 / 10) (by norm_num) le_rfl) hNtr hNsm hNmr hNsl eB eB24 e4 eM elc eCa eBN eL₀
    eQ9 (by linarith) eL ems eNY ebud eZ eHJ eJJ ecov egb1 egb2 ex₀ Jf hJl hJu Anat L hAY hLY
    hAL hsub hdiff hlong
  refine mixedQ_rep_mono hrep ?_
  have hAs : (P.natDegree : ℝ) + 5 ≤ mixedAstar P.natDegree := by
    unfold mixedAstar; have : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _; linarith
  have hc1 : mixedQcerrI P.natDegree ε κ ≤ mixedQZeta1 P.natDegree * ε :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : mixedQcerrI P.natDegree ε κ ≤ min κ (1 / 2) / 2 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : mixedQcerrI P.natDegree ε κ ≤ 1 / 2 := by linarith
  have hE := mixedQ_typeI_errY (P.natDegree : ℝ) hY1 rfl hζ0 hε (by linarith) hq
    (mixedQ_radix_ge hq hε hN1) hQε (Nat.cast_nonneg _) (mixedQ_nZ_le (s := P.natDegree) hε hL0 hsc)
    hCA1 hCtr h12
    hc1 hc2 hAs hT4 hc3 (by linarith)
  refine hE.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold mixedQCerrI
  linarith

end GelfondSarnak.LocalLaws
