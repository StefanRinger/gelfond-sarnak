import GelfondSarnak.LocalLaws.MixedLargeQSTypeIC

/-!
# Mixed character bounds, case Q, Type I: one long box

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Q, Type I. The representation of `Y^{-1} ∑_{y ∈ J} f(m₁ y)` for an interval `J` that
contains a long box `[A₀, A₀ + L)` up to one point, with an explicit error in `N`, `Q` and `Y`.

* `mixedQ_typeI_long`: the long case.

Deviation (as in the earlier files of case Q): the inputs `MixedQTransI`, `MixedQGB`,
`MixedQSmB`, `MixedQMR`, `MixedQSlI` are the hypothesis-free statements
`mixedQ_transI`, `mixedQ_gb`, `mixedQ_smB`, `mixedQ_MR`, `mixedQ_slI` of
`MixedLargeQSLongI`; they are passed as inputs so that the thresholds stay explicit.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open Classical in
set_option maxHeartbeats 1600000 in
/-- Paper: `cllt:mixed-translation` and `cllt:mixed-tests`, case Q, Type I: one long box
`[A₀, A₀ + L) ⊂ J` with `L ≥ Y^{1-c'}` and at most one point of `J` outside it. The window
`J_z` is the largest with `Q^{J_z} ≤ X^s Y^{-1/100}` (`mixedQ_window`); the translation
`U = ⌈N^{K^{11}}⌉` (`MixedQTransI`), the tests (`mixedQ_hyp_typeI`), the representation
(`mixedQ_typeI_rep`) and the counts (`mixedQ_typeI_errs`) give the stated error. All size
conditions at the scale `N` are inputs here; `mixedSamplingTypeIQ_holds` provides them for
large `Y`. -/
theorem mixedQ_typeI_long {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {υ : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 20) {CA Lstar : ℝ} (hCA : 0 ≤ CA) (hL : 0 < Lstar + 1)
    (hLs : 3 * ((P.natDegree : ℝ) + 2) ≤ Lstar) (hS : MixedQZSmoothStatement)
    {Ctr N₀tr : ℝ} (hTR : MixedQTransI P.natDegree Ctr N₀tr)
    {η κ L₀ : ℝ} (hη0 : 0 ≤ η) (hηs : η ≤ P.natDegree) (hκ : 0 < κ)
    (hGB : MixedQGB P.natDegree η κ L₀)
    {N₀sm : ℝ} (hSM : MixedQSmB P.natDegree (mixedK 1 (P.natDegree + 1)) N₀sm)
    {N₀mr : ℝ} (hMR : MixedQMR P.natDegree N₀mr)
    {ε Csl N₀sl : ℝ} (hSL : MixedQSlI P hP1 q hq (mixedQCS υ hυ CA Lstar hCA hL) ε Csl N₀sl)
    {Ca x₀ CR : ℝ} (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca) (hx₀ : 0 ≤ x₀)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 20000) (hεs : ((P.natDegree : ℝ) + 2) * ε ≤ 1)
    {N Y X : ℝ} (hsc : MixedQScaleOK q ε N) (hQ2 : (2 : ℝ) < mixedQRadix q ε N)
    (θ α : ℝ) (D : Polynomial ℝ) (hD : D.natDegree ≤ k)
    (m₁ : ℕ) (hm₁ : 1 ≤ m₁) (hXY : X = m₁ * Y) (hY1 : 1 ≤ Y)
    (hne : Nonempty (MixedQLab 1 (mixedQnO q P.natDegree Lstar ε N)
      (mixedQnZ q P.natDegree Lstar ε N)))
    (hfr : MixedFrameOK (mixedQFrame 1 q P.natDegree Lstar ε N hne) N (mixedQRadix q ε N : ℝ) ε
      0 CA (1 / 2) (Lstar + 1))
    (hroot : ∀ (b : (mixedQFrame 1 q P.natDegree Lstar ε N hne).L) (k : Fin 2 → ℤ),
      (∀ m, |(k m : ℝ)| ≤ N ^ (1 / 10 : ℝ)) →
      (mixedQR0 q P.natDegree ε N : ℝ) ^ P.natDegree *
        |cupRow k ((mixedQFrame 1 q P.natDegree Lstar ε N hne).v b)| ≤ N ^ (-(6 / 10 : ℝ)))
    (hNtr : N₀tr ≤ N) (hNsm : N₀sm ≤ N) (hNmr : N₀mr ≤ N) (hNsl : N₀sl ≤ N)
    -- sizes at the scale `N`
    (eB : (csmp4Bp P : ℝ) ≤ N) (eB24 : 2 * (csmp4Bp P : ℝ) ≤ N ^ (24 / 100 : ℝ))
    (e4 : 4 ≤ N ^ (99 / 1000 : ℝ)) (eM : N ^ (1 / 1000 : ℝ) + 1 ≤ N ^ (1 / 20 : ℝ))
    (elc : (P.leadingCoeff : ℝ) ≤ N ^ (1 / 2000 : ℝ))
    (eCa : ((P.natDegree : ℝ) + 1) ^ 4 * Ca * 48 ^ P.natDegree ≤ N)
    (eBN : 8 * (csmp4Bp P : ℝ) * (csmp4A P P.natDegree : ℝ) ≤ N)
    (eL₀ : L₀ ≤ N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11))
    (eQ9 : 2 * Csl ≤ (mixedQRadix q ε N : ℝ) ^ 9)
    -- mixed sizes
    {c' : ℝ} (hc' : 0 ≤ 1 - c')
    (eL : N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) ≤ Y ^ (1 - c'))
    (ems : (m₁ : ℝ) ^ P.natDegree ≤ N ^ (1 / 2000 : ℝ)) (eNY : N ^ 2 ≤ Y)
    (ebud : N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * (N ^ 2 + N * N ^ ((P.natDegree : ℝ) + 2) *
      (N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1) * N) ≤ N ^ (-2 : ℝ) * Y)
    (eZ : N ^ 2 + N * N ^ ((P.natDegree : ℝ) + 2) *
      (N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1) * N + 1 ≤ Y)
    (eHJ : (mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3) ≤
      X ^ P.natDegree * Y ^ (-(1 / 100 : ℝ)))
    (eJJ : X ^ P.natDegree * Y ^ (-(1 / 100 : ℝ)) ≤ N ^ Lstar)
    (ecov : CR * (2 * X) ^ P.natDegree < N ^ Lstar)
    (egb1 : 2 * (mixedQRadix q ε N : ℝ) ^ 5 * ((P.leadingCoeff : ℝ) * (m₁ : ℝ) ^ P.natDegree) *
      Y ^ η ≤ 4 * N ^ ((P.natDegree : ℝ) + 3) * (mixedQRadix q ε N : ℝ))
    (egb2 : 8 * (X ^ P.natDegree * Y ^ (-(1 / 100 : ℝ))) * (mixedQRadix q ε N : ℝ) ^ 5 *
      (csmp4Bp P : ℝ) ≤ Y ^ ((1 - c') * ((P.natDegree : ℝ) - η)))
    (ex₀ : x₀ ≤ Y)
    -- the box
    (J : Finset ℕ) (hJl : ∀ n ∈ J, Y ≤ n) (hJu : ∀ n ∈ J, (n : ℝ) < 2 * Y)
    (Anat L : ℕ) (hAY : Y ≤ Anat) (hLY : (L : ℝ) ≤ Y) (hAL : (Anat : ℝ) + L ≤ 2 * Y + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hlong : Y ^ (1 - c') ≤ L) :
    MixedCharLocalRepQ (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl)
        (mixedQCS υ hυ CA Lstar hCA hL)) ε N k α Y
      (mixedQGI P q θ α D m₁) J
      (Ctr * N ^ (-2 : ℝ) + 4 * (mixedQnZ q P.natDegree Lstar ε N : ℝ) * costsCA 1 *
          (((mixedQRadix q ε N : ℝ) ^ 4)⁻¹ + 2 * (mixedQRadix q ε N : ℝ) ^ 6 *
            Y ^ (-min κ (1 / 2))) +
        12 * (mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3) *
          N ^ (-mixedAstar P.natDegree) +
        N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * (N ^ 2 + N * N ^ ((P.natDegree : ℝ) + 2) *
          (N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1) * N) *
          (2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) * Y ^ (1 / 100 : ℝ) + 5) / Y +
        1 / Y) := by
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  have hY0 : 0 < Y := by linarith
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hQ1 : (1 : ℝ) < mixedQRadix q ε N := hsc.Q_gt
  have hQ0 : (0 : ℝ) < mixedQRadix q ε N := by linarith
  have hQle : (mixedQRadix q ε N : ℝ) ≤ N ^ ε := mixedQ_radix_le hq hε hN1.le
  have hN4 : 4 ≤ N := e4.trans (by
    calc N ^ (99 / 1000 : ℝ) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
      _ = N := Real.rpow_one N)
  have hε100 : ε ≤ 1 / 100 := by linarith
  have hXY' : Y ≤ X := by rw [hXY]; nlinarith
  have hX0 : 0 < X := by linarith
  have hs0 : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _
  have hL0 : 0 ≤ Lstar := by linarith
  -- `T ≤ N`, `D_0, M_b ≤ N^{s+2}`
  have hT1 : 1 ≤ mixedQT q ε N := (mixedQ_T_le hQ2.le).1
  have hTN : (mixedQT q ε N : ℝ) ≤ N := by
    have h1 := (mixedQ_T_le (Q := (mixedQRadix q ε N : ℝ)) hQ2.le).2
    calc (mixedQT q ε N : ℝ) ≤ (mixedQRadix q ε N : ℝ) ^ (10001 : ℝ) := h1
      _ ≤ (N ^ ε) ^ (10001 : ℝ) := Real.rpow_le_rpow (by positivity) hQle (by norm_num)
      _ = N ^ (ε * 10001) := by rw [← Real.rpow_mul hN0.le]
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by nlinarith)
      _ = N := Real.rpow_one N
  have hQs : (mixedQRadix q ε N : ℝ) ^ (P.natDegree + 2) ≤ N := by
    calc (mixedQRadix q ε N : ℝ) ^ (P.natDegree + 2) ≤ (N ^ ε) ^ (P.natDegree + 2) :=
          pow_le_pow_left₀ (by positivity) hQle _
      _ = N ^ (((P.natDegree : ℝ) + 2) * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le hεs
      _ = N := Real.rpow_one N
  have hMb : (mixedQMb q P.natDegree ε N : ℝ) ≤ N ^ ((P.natDegree : ℝ) + 2) := by
    refine (mixedQ_Mb_le hε hsc).trans ?_
    have e : N ^ ((P.natDegree : ℝ) + 2) = N * N ^ ((P.natDegree : ℝ) + 1) := by
      rw [show (P.natDegree : ℝ) + 2 = 1 + ((P.natDegree : ℝ) + 1) by ring, Real.rpow_add hN0,
        Real.rpow_one]
    rw [e]; exact mul_le_mul_of_nonneg_right hQs (by positivity)
  have hD0 : (mixedQD0 q P.natDegree ε N : ℝ) ≤ N ^ ((P.natDegree : ℝ) + 2) :=
    (mixedQ_D0_le_Mb hε hsc).trans hMb
  have hD1 : 1 ≤ mixedQD0 q P.natDegree ε N := mixedQD0_pos (by omega) _ _ _
  have hMb1 : 1 ≤ mixedQMb q P.natDegree ε N :=
    Nat.one_le_pow _ _ (mixedQ_radix_one_le (by omega) ε N)
  have hD0' : (mixedQD0 q P.natDegree ε N : ℝ) ≤
      N ^ ((2 * 1 + (P.natDegree + 1) + 3 : ℕ) : ℝ) :=
    hD0.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; linarith))
  have hMb' : (mixedQMb q P.natDegree ε N : ℝ) ≤ N ^ ((P.natDegree + 1 + 2 : ℕ) : ℝ) :=
    hMb.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; linarith))
  have hBpN2 : (csmp4Bp P : ℝ) ≤ N ^ 2 := eB.trans (by nlinarith)
  -- `U = ⌈N^{K^{11}}⌉`
  obtain ⟨U, hUd⟩ : ∃ U : ℕ, U = ⌈N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11)⌉₊ := ⟨_, rfl⟩
  have hUge : N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) ≤ U := hUd ▸ Nat.le_ceil _
  have hUle : (U : ℝ) ≤ N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1 :=
    hUd ▸ (Nat.ceil_lt_add_one (by positivity)).le
  have hNK1 : 1 ≤ N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) :=
    Real.one_le_rpow hN1.le (by positivity)
  have hU1 : 1 ≤ U := by exact_mod_cast hNK1.trans hUge
  have hLK : N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) ≤ L := eL.trans hlong
  have hL1 : (1 : ℝ) ≤ L := hNK1.trans hLK
  -- the translation
  have hBDUT : ((csmp4Bp P * mixedQD0 q P.natDegree ε N : ℕ) : ℝ) * U * mixedQT q ε N ≤
      N * N ^ ((P.natDegree : ℝ) + 2) * (N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1) * N := by
    push_cast
    have h1 : (csmp4Bp P : ℝ) * mixedQD0 q P.natDegree ε N ≤ N * N ^ ((P.natDegree : ℝ) + 2) :=
      mul_le_mul eB hD0 (by positivity) hN0.le
    have h2 := mul_le_mul h1 hUle (by positivity) (by positivity)
    exact mul_le_mul h2 hTN (by positivity) (by positivity)
  have hbud : N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * (N ^ 2 +
      ((csmp4Bp P * mixedQD0 q P.natDegree ε N : ℕ) : ℝ) * U * mixedQT q ε N) ≤
      1 * N ^ (-2 : ℝ) * Y := by
    rw [one_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hBDUT) (by positivity)) ebud
  obtain ⟨bad, -, hind, htrF⟩ := hTR N hNtr Y (Anat : ℤ) L hLK hLY U (mixedQT q ε N)
    (csmp4Bp P) (mixedQD0 q P.natDegree ε N) hUge hT1 hBpN2 hTN hD1 hD0' hbud
  have hmass := (htrF (fun _ => 0) (fun _ => by simp)).2
  -- the tests of case Q
  have hms1000 : (m₁ : ℝ) ^ P.natDegree ≤ N ^ (1 / 1000 : ℝ) :=
    ems.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
  have hmsN : (m₁ : ℝ) ^ P.natDegree ≤ N :=
    ems.trans ((Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num : (1 / 2000 : ℝ) ≤ 1)).trans
      (Real.rpow_one N).le)
  have hbox : ∀ n < L, Y ≤ (((Anat : ℤ) + n : ℤ) : ℝ) ∧ (((Anat : ℤ) + n : ℤ) : ℝ) < 2 * Y := by
    intro n hn
    have hmem : ((Anat : ℤ) + n).toNat ∈ J :=
      hsub (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))
    have hc : ((((Anat : ℤ) + n).toNat : ℕ) : ℝ) = (((Anat : ℤ) + n : ℤ) : ℝ) := by
      have : ((Anat : ℤ) + n).toNat = Anat + n := by omega
      rw [this]; push_cast; ring
    have h1 := hJl _ hmem
    have h2 := hJu _ hmem
    rw [hc] at h1 h2
    exact ⟨h1, h2⟩
  have hlc0 : (0 : ℝ) < P.leadingCoeff := by exact_mod_cast hlead
  have hC : (P.leadingCoeff : ℝ) * (m₁ : ℝ) ^ P.natDegree ≤ N ^ (1 / 1000 : ℝ) := by
    have := mul_le_mul elc ems (by positivity) (by positivity)
    rwa [← Real.rpow_add hN0, show (1 / 2000 : ℝ) + 1 / 2000 = 1 / 1000 by norm_num] at this
  have hB24 : 2 / (1 / (csmp4Bp P : ℝ)) ≤ N ^ (24 / 100 : ℝ) := by
    rw [div_div_eq_mul_div, div_one]; exact eB24
  have hM : N ^ (1 / 1000 : ℝ) ≤ ⌊N ^ (1 / 20 : ℝ)⌋₊ := by
    have := Nat.sub_one_lt_floor (N ^ (1 / 20 : ℝ))
    linarith
  have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans (hCa 0 (Nat.zero_le _))
  have hZz : ((P.natDegree : ℝ) + 1) ^ 4 * (Ca * 48 ^ P.natDegree * 1 ^ P.natDegree * 1 *
        |((m₁ : ℤ) : ℝ)| ^ P.natDegree *
        N ^ (1 - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ))) ≤
      N ^ (-(2 * mixedAstar P.natDegree)) := by
    rw [Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m₁), one_pow, mul_one,
      mul_one]
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = N ^ (1 - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ)) := ⟨_, rfl⟩
    rw [← hE]
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    calc ((P.natDegree : ℝ) + 1) ^ 4 * (Ca * 48 ^ P.natDegree * (m₁ : ℝ) ^ P.natDegree * E)
        = (((P.natDegree : ℝ) + 1) ^ 4 * Ca * 48 ^ P.natDegree) * (m₁ : ℝ) ^ P.natDegree * E := by
          ring
      _ ≤ N * N * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul eCa hmsN (by positivity) hN0.le) hE0
      _ = N ^ (3 - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ)) := by
          rw [hE, show (3 : ℝ) - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ) =
            1 + 1 + (1 - ((100 * (P.natDegree + 1 + 5) : ℕ) : ℝ)) by ring, Real.rpow_add hN0,
            Real.rpow_add hN0, Real.rpow_one]
      _ ≤ N ^ (-(2 * mixedAstar P.natDegree)) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1.le
          unfold mixedAstar; push_cast; linarith
  have hmean : ∀ y : ℝ, CSampRowIndep 1 1 (P.natDegree + 1) {P.natDegree}
      (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) N (mixedK 1 (P.natDegree + 1)) y → ∀ β : ℚ,
      (β * mixedQMb q P.natDegree ε N).den = 1 →
      ‖intervalMean 1 U (fun u => (mixedsW 1 (P.natDegree + 1) {P.natDegree} 1 N
        (mixedQD0 q P.natDegree ε N) (costsAlpha mixedZeckA) (fun _ => (1 : ℤ)) y u : ℂ) *
          eR ((u : ℝ) * β)) - (if β.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ) := by
    intro y hy β hβ
    refine (hMR N hNmr 1 (by norm_num) {P.natDegree} (costsAlpha mixedZeckA)
      (fun _ => (1 : ℤ)) y hy (mixedQD0 q P.natDegree ε N) hD1 hD0'
      (mixedQMb q P.natDegree ε N) hMb1 hMb' U hUge β hβ).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hN1.le
    have : (1 : ℝ) ≤ mixedK 1 (P.natDegree + 1) := by
      have := mixedQ_K_ge P.natDegree; linarith
    nlinarith
  have hNYc : N ^ 2 ≤ ((⌈Y⌉₊ : ℕ) : ℝ) := eNY.trans (Nat.le_ceil Y)
  have hCsl : 2 * (Csl * (mixedQRadix q ε N : ℝ) ^ (-10 : ℝ)) ≤
      ((mixedQRadix q ε N : ℝ))⁻¹ := by
    have e : ((mixedQRadix q ε N : ℝ))⁻¹ =
        (mixedQRadix q ε N : ℝ) ^ 9 * (mixedQRadix q ε N : ℝ) ^ (-10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hQ0]; norm_num; rw [Real.rpow_neg_one]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right eQ9 (by positivity)
  have hB2' : ((csmp4Bp P * 1 : ℕ) : ℝ) ≤ N ^ 2 := by rw [mul_one]; exact hBpN2
  have hHyp := mixedQ_hyp_typeI hP hP1 hlead hq hυ hCA hL hY1 hε hε100 hsc m₁ hm₁ hne hroot
    (Anat : ℤ) L bad U hind hmass hbox hC hB24 e4 hM hCa hTN hB2' hZz hmean
    (hSL N hNsl m₁ hm₁ hms1000 ⌈Y⌉₊ U hNYc hU1) hCsl
  -- the window and the representation
  obtain ⟨Jz, hidx, hJz1, hJzle, hJzlt⟩ := mixedQ_window (s := P.natDegree) hε (by linarith) hsc
    hQ2 hLs eHJ eJJ
  have hrep := mixedQ_typeI_rep hP hP1 hq k hυ hCA hL hS hε hsc hN4 θ α D hD m₁ hm₁ hXY hY1 hne
    hfr hRmono hCR hCR0 ecov hL0 Jz hidx J hJu Anat L hAY (ex₀.trans hAY) hsub bad U
    (fun F hF => (htrF F hF).1) hHyp
  refine mixedQ_rep_mono hrep ?_
  have hZb : (mixedQZI P q ε N U : ℝ) ≤ N ^ 2 + N * N ^ ((P.natDegree : ℝ) + 2) *
      (N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) + 1) * N := by
    have h1 : ((⌊N ^ 2⌋₊ : ℕ) : ℝ) ≤ N ^ 2 := Nat.floor_le (by positivity)
    have e : (mixedQZI P q ε N U : ℝ) = ((⌊N ^ 2⌋₊ : ℕ) : ℝ) +
        ((csmp4Bp P * mixedQD0 q P.natDegree ε N : ℕ) : ℝ) * U * mixedQT q ε N := by
      unfold mixedQZI; push_cast; ring
    rw [e]; linarith
  have hdif : (((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℕ) :
      ℝ) ≤ 1 := by exact_mod_cast hdiff
  have hmsN' : (m₁ : ℝ) ^ P.natDegree ≤ N := hmsN
  exact mixedQ_typeI_errs hP hP1 hlead hq hυ hCA hL hη0 hηs hGB hSM hε hε100 hsc hQ2 hNsm m₁ hm₁
    hXY hY1 hRmono hCR Jz hJz1 hJzle hJzlt Anat L hAY hLY hAL (ex₀.trans hAY) hc' hlong eL eL₀
    egb1 egb2 eBN hmsN' U hZb eZ Ctr _ hdif

end GelfondSarnak.LocalLaws
