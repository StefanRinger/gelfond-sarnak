import GelfondSarnak.LocalLaws.MixedLargeQSTypeIB

/-!
# Mixed character bounds, case Q, Type I: the counted errors of a long box

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, Type I: the
three exceptional counts of the representation of a long box are bounded by the grid count
(`MixedQGB`, Lemma `a:grid-stability`), the arc count of the smoothed lower Zeckendorf
functions (`MixedQSmB`, with the Liouville gap `mixedQ_gap_typeI`) and the high-word count
(`mixedQ_termchange_card`), and the counted error is at most
`C_t N^{-2} + 4 n_Z C_A (Q^{-4} + 2 Q^6 Y^{-κ'}) + 12 Q N^{s+3−A_*} +
N^K Z_b (2 C_R 3^s Q Y^{1/100} + 5)/Y + 1/Y`.

* `mixedQ_typeI_errs`: the error inequality.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

open Classical in
set_option maxHeartbeats 1600000 in
/-- Paper: `cllt:mixed-translation`, case Q, Type I: the counted error of a long box. -/
theorem mixedQ_typeI_errs {P : Polynomial ℚ} (hP : IntValuedPos P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {q : ℕ} (hq : 2 ≤ q) {υ : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 20)
    {CA Lstar : ℝ} (hCA : 0 ≤ CA) (hL : 0 < Lstar + 1)
    {η κ L₀ : ℝ} (hη0 : 0 ≤ η) (hηs : η ≤ P.natDegree) (hGB : MixedQGB P.natDegree η κ L₀)
    {N₀sm : ℝ} (hSM : MixedQSmB P.natDegree (mixedK 1 (P.natDegree + 1)) N₀sm)
    {ε N Y X : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hsc : MixedQScaleOK q ε N)
    (hQ2 : (2 : ℝ) < mixedQRadix q ε N) (hNsm : N₀sm ≤ N)
    (m₁ : ℕ) (hm₁ : 1 ≤ m₁) (hXY : X = m₁ * Y) (hY1 : 1 ≤ Y)
    {x₀ CR : ℝ}
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (Jz : ℕ) (hJz1 : 1 ≤ Jz)
    (hJzle : (mixedQRadix q ε N : ℝ) ^ Jz ≤ X ^ P.natDegree * Y ^ (-(1 / 100 : ℝ)))
    (hJzlt : X ^ P.natDegree * Y ^ (-(1 / 100 : ℝ)) < (mixedQRadix q ε N : ℝ) ^ (Jz + 1))
    (Anat L : ℕ) (hAY : Y ≤ Anat) (hLY : (L : ℝ) ≤ Y) (hAL : (Anat : ℝ) + L ≤ 2 * Y + 1)
    (hx₀ : x₀ ≤ Anat) {c' : ℝ} (hc' : 0 ≤ 1 - c') (hlong : Y ^ (1 - c') ≤ L)
    (eL : N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) ≤ Y ^ (1 - c'))
    (eL₀ : L₀ ≤ N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11))
    (egb1 : 2 * (mixedQRadix q ε N : ℝ) ^ 5 * ((P.leadingCoeff : ℝ) * (m₁ : ℝ) ^ P.natDegree) *
      Y ^ η ≤ 4 * N ^ ((P.natDegree : ℝ) + 3) * (mixedQRadix q ε N : ℝ))
    (egb2 : 8 * (X ^ P.natDegree * Y ^ (-(1 / 100 : ℝ))) * (mixedQRadix q ε N : ℝ) ^ 5 *
      (csmp4Bp P : ℝ) ≤ Y ^ ((1 - c') * ((P.natDegree : ℝ) - η)))
    (eBN : 8 * (csmp4Bp P : ℝ) * (csmp4A P P.natDegree : ℝ) ≤ N)
    (hmsN : (m₁ : ℝ) ^ P.natDegree ≤ N)
    (U : ℕ) {Zb : ℝ} (hZb : (mixedQZI P q ε N U : ℝ) ≤ Zb) (eZ : Zb + 1 ≤ Y)
    (Ctr dif : ℝ) (hdif : dif ≤ 1) :
    Ctr * N ^ (-2 : ℝ) +
        2 * ((((Finset.range L).filter (fun n : ℕ =>
            mixedQGridBad (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
              Lstar ε N Jz ((Anat : ℤ) + n))).card : ℝ) +
          (((Finset.range L).filter (fun n : ℕ =>
            mixedQSmoothBad (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
              ε N (N ^ (-mixedAstar P.natDegree)) ((Anat : ℤ) + n))).card : ℝ)) / Y +
        N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * (((Finset.range L).filter (fun n : ℕ =>
          mixedQTermChange (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
            (mixedQZh q ε N Jz) (mixedQZI P q ε N U) ((Anat : ℤ) + n))).card : ℝ) / Y +
        dif / Y ≤
      Ctr * N ^ (-2 : ℝ) + 4 * (mixedQnZ q P.natDegree Lstar ε N : ℝ) * costsCA 1 *
          (((mixedQRadix q ε N : ℝ) ^ 4)⁻¹ + 2 * (mixedQRadix q ε N : ℝ) ^ 6 *
            Y ^ (-min κ (1 / 2))) +
        12 * (mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3) *
          N ^ (-mixedAstar P.natDegree) +
        N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * Zb *
          (2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) * Y ^ (1 / 100 : ℝ) + 5) / Y +
        1 / Y := by
  have hN1 : 1 < N := hsc.N_gt
  have hN0 : 0 < N := by linarith
  have hY0 : 0 < Y := by linarith
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hQ1 : (1 : ℝ) < mixedQRadix q ε N := hsc.Q_gt
  have hQ0 : (0 : ℝ) < mixedQRadix q ε N := by linarith
  have hX0 : 0 < X := by rw [hXY]; positivity
  have hNK1 : 1 ≤ N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) :=
    Real.one_le_rpow hN1.le (by positivity)
  have hLK : N ^ ((mixedK 1 (P.natDegree + 1) : ℝ) ^ 11) ≤ L := eL.trans hlong
  have hL1 : (1 : ℝ) ≤ L := hNK1.trans hLK
  have hA1 : (1 : ℝ) ≤ ((Anat : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨hrd, hmono⟩ := mixedQ_readings
    (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁) hP m₁ hm₁ (fun _ => rfl)
    hRmono hCR (Anat : ℤ) (by push_cast; exact hx₀) hA1
  have hCR0 : 0 ≤ CR := by
    have h := hCR 1 le_rfl
    rw [one_pow, mul_one] at h
    exact (abs_nonneg _).trans h
  -- the grid readings
  have hR5 : (mixedQRadix q ε N : ℝ) ^ 5 ≤ (⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ : ℝ) := Nat.le_ceil _
  have hR2 : (⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ : ℝ) ≤ 2 * (mixedQRadix q ε N : ℝ) ^ 5 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (mixedQRadix q ε N : ℝ) ^ 5 by positivity)
    have h2 : (1 : ℝ) ≤ (mixedQRadix q ε N : ℝ) ^ 5 := one_le_pow₀ hQ1.le
    linarith
  have hHz4 : 4 ≤ mixedQHz q P.natDegree ε N := by
    have h1 : ((P.natDegree : ℝ) + 3) * Real.logb (mixedQRadix q ε N : ℝ) N ≤
        mixedQHz q P.natDegree ε N := Nat.le_ceil _
    have h2 : (100 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have h3 := hsc.logb_ge
    have h4 : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _
    have h5 : (4 : ℝ) ≤ mixedQHz q P.natDegree ε N := by nlinarith
    exact_mod_cast h5
  have hlc0 : (0 : ℝ) < P.leadingCoeff := by exact_mod_cast hlead
  have hΛ0 : 0 ≤ (P.leadingCoeff : ℝ) * (m₁ : ℝ) ^ P.natDegree := by positivity
  have hΛ : ∀ i, |((mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁).P.leadingCoeff : ℝ) *
      ((mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁).mm i : ℝ) ^ P.natDegree| ≤
      (P.leadingCoeff : ℝ) * (m₁ : ℝ) ^ P.natDegree := fun i => by
    show |(P.leadingCoeff : ℝ) * (((m₁ : ℤ) : ℝ)) ^ P.natDegree| ≤ _
    rw [Int.cast_natCast, abs_of_nonneg hΛ0]
  have hup : (⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ : ℝ) *
      ((P.leadingCoeff : ℝ) * (m₁ : ℝ) ^ P.natDegree) ≤
      4 * (mixedQRadix q ε N : ℝ) ^ (mixedQHz q P.natDegree ε N + 1) * (L : ℝ) ^ (-η) := by
    have hLη : Y ^ (-η) ≤ (L : ℝ) ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hLY (by linarith)
    have hQHz : N ^ ((P.natDegree : ℝ) + 3) * (mixedQRadix q ε N : ℝ) ≤
        (mixedQRadix q ε N : ℝ) ^ (mixedQHz q P.natDegree ε N + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (mixedQ_pow_exp_ge hε (by positivity) hsc) hQ0.le
    have hYη : Y ^ η * Y ^ (-η) = 1 := by
      rw [← Real.rpow_add hY0, add_neg_cancel, Real.rpow_zero]
    have h1 : 2 * (mixedQRadix q ε N : ℝ) ^ 5 * ((P.leadingCoeff : ℝ) * (m₁ : ℝ) ^ P.natDegree) ≤
        4 * N ^ ((P.natDegree : ℝ) + 3) * (mixedQRadix q ε N : ℝ) * Y ^ (-η) := by
      have h := mul_le_mul_of_nonneg_right egb1 (show (0 : ℝ) ≤ Y ^ (-η) by positivity)
      rw [mul_assoc _ (Y ^ η), hYη, mul_one] at h
      exact h
    have h2 : 4 * N ^ ((P.natDegree : ℝ) + 3) * (mixedQRadix q ε N : ℝ) * Y ^ (-η) ≤
        4 * (mixedQRadix q ε N : ℝ) ^ (mixedQHz q P.natDegree ε N + 1) * (L : ℝ) ^ (-η) := by
      have := mul_le_mul hQHz hLη (by positivity) (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_right hR2 hΛ0).trans (h1.trans h2)
  have hlow : 4 * (mixedQRadix q ε N : ℝ) ^ Jz * ⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ *
      (csmp4Bp P : ℝ) ≤ (L : ℝ) ^ ((P.natDegree : ℝ) - η) := by
    have hB0 : (0 : ℝ) ≤ csmp4Bp P := Nat.cast_nonneg _
    have h1 : 4 * (mixedQRadix q ε N : ℝ) ^ Jz * ⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ *
        (csmp4Bp P : ℝ) ≤
        8 * (X ^ P.natDegree * Y ^ (-(1 / 100 : ℝ))) * (mixedQRadix q ε N : ℝ) ^ 5 *
          (csmp4Bp P : ℝ) := by
      have h := mul_le_mul hJzle hR2 (by positivity) (by positivity)
      have h' := mul_le_mul_of_nonneg_right h hB0
      linarith
    have h2 : Y ^ ((1 - c') * ((P.natDegree : ℝ) - η)) ≤ (L : ℝ) ^ ((P.natDegree : ℝ) - η) := by
      rw [Real.rpow_mul hY0.le]
      exact Real.rpow_le_rpow (by positivity) hlong (by linarith)
    linarith
  have hgbc := hGB (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁) rfl hlead
    (mixedQ_Bp_den P P.natDegree) Lstar ε N Jz hQ2 hHz4 L (eL₀.trans hLK) (Anat : ℤ)
    (fun i z hz => (hrd i z hz).1) _ hΛ hup hlow
  have hCA1 : 0 ≤ costsCA 1 := by unfold costsCA; positivity
  have E1 := mixedQ_gb_err hgbc (Nat.cast_nonneg _) hCA1 hQ0 hL1 hLY hR5 hR2
  have E1' : 2 * (((Finset.range L).filter (fun n : ℕ =>
      mixedQGridBad (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
        Lstar ε N Jz ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      4 * (mixedQnZ q P.natDegree Lstar ε N : ℝ) * costsCA 1 *
        (((mixedQRadix q ε N : ℝ) ^ 4)⁻¹ + 2 * (mixedQRadix q ε N : ℝ) ^ 6 *
          Y ^ (-min κ (1 / 2))) := by
    refine le_of_le_of_eq E1 ?_
    show 4 * ((1 * mixedQnZ q P.natDegree Lstar ε N : ℕ) : ℝ) * costsCA 1 *
      (((mixedQRadix q ε N : ℝ) ^ 4)⁻¹ + 2 * (mixedQRadix q ε N : ℝ) ^ 6 *
        Y ^ (-min κ (1 / 2))) = _
    rw [one_mul]
  -- the smoothed lower functions
  have hK2 : 2 ≤ mixedK 1 (P.natDegree + 1) := by
    have := mixedQ_K_ge P.natDegree; exact_mod_cast this
  have hsmc := hSM N hNsm (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁) rfl ε
    (fun i => mixedQ_gap_typeI hlead hK2 hN1.le m₁ hm₁ hmsN eBN) L hLK (Anat : ℤ)
  have hHz1 : 1 ≤ mixedQHz q P.natDegree ε N := by omega
  have hqh : (COst.q mixedZeckA (mixedQZh q ε N (mixedQHz q P.natDegree ε N)) : ℝ) ≤
      2 * ((mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3)) :=
    (mixedQZh_bounds hQ1 hHz1).2.trans (mul_le_mul_of_nonneg_left
      (mixedQ_pow_exp_le (q := q) hε (a := (P.natDegree : ℝ) + 3) (by positivity) hsc)
      (by norm_num))
  have hρ0 : 0 ≤ N ^ (-mixedAstar P.natDegree) := by positivity
  have E2 : 2 * (((Finset.range L).filter (fun n : ℕ =>
      mixedQSmoothBad (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
        ε N (N ^ (-mixedAstar P.natDegree)) ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      12 * (mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3) *
        N ^ (-mixedAstar P.natDegree) := by
    have h1 : (((Finset.range L).filter (fun n : ℕ =>
        mixedQSmoothBad (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
          ε N (N ^ (-mixedAstar P.natDegree)) ((Anat : ℤ) + n))).card : ℝ) ≤
        3 * (2 * ((mixedQRadix q ε N : ℝ) * N ^ ((P.natDegree : ℝ) + 3))) *
          N ^ (-mixedAstar P.natDegree) * Y := by
      refine hsmc.trans ?_
      show ((1 : ℕ) : ℝ) * _ ≤ _
      rw [Nat.cast_one, one_mul]
      have h2 := mul_le_mul_of_nonneg_left hqh (show (0 : ℝ) ≤ 3 by norm_num)
      have h3 := mul_le_mul_of_nonneg_right h2 hρ0
      exact mul_le_mul h3 hLY (by positivity) (by positivity)
    rw [div_le_iff₀ hY0]
    nlinarith
  -- the high words
  have hLp : 1 ≤ mixedQZh q ε N Jz := mixedQZh_pos hQ1 hJz1
  have hDm : ∀ i, mixedQVN (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁) i
      ((Anat : ℤ) + ((L + mixedQZI P q ε N U : ℕ) : ℤ)) ≤
      mixedQVN (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁) i (Anat : ℤ) +
        ⌊CR * (3 * X) ^ P.natDegree⌋₊ := by
    intro i
    have hz : (((Anat : ℤ) + ((L + mixedQZI P q ε N U : ℕ) : ℤ) : ℤ) : ℝ) =
        (Anat : ℝ) + L + (mixedQZI P q ε N U : ℝ) := by push_cast; ring
    have hzY : (((Anat : ℤ) + ((L + mixedQZI P q ε N U : ℕ) : ℤ) : ℤ) : ℝ) ≤ 3 * Y := by
      rw [hz]; linarith
    have hz0 : (0 : ℝ) ≤ (((Anat : ℤ) + ((L + mixedQZI P q ε N U : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [hz]; positivity
    obtain ⟨h1, h2⟩ := hrd i ((Anat : ℤ) + ((L + mixedQZI P q ε N U : ℕ) : ℤ)) (by omega)
    have h3 : (m₁ : ℝ) * (((Anat : ℤ) + ((L + mixedQZI P q ε N U : ℕ) : ℤ) : ℤ) : ℝ) ≤
        3 * X := by rw [hXY]; nlinarith
    have h4 : ((mixedQVN (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁) i
        ((Anat : ℤ) + ((L + mixedQZI P q ε N U : ℕ) : ℤ)) : ℕ) : ℝ) ≤
        CR * (3 * X) ^ P.natDegree := by
      rw [h1]
      exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 _) hCR0)
    have h5 := Nat.le_floor h4
    omega
  have htcc := mixedQ_termchange_card
    (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁) (Anat : ℤ) L
    (mixedQZh q ε N Jz) (mixedQZI P q ε N U) hLp hmono _ hDm
  have hquot := mixedQ_tc_quot hQ1 hJz1 ⌊CR * (3 * X) ^ P.natDegree⌋₊
  have htc' : (((Finset.range L).filter (fun n : ℕ =>
      mixedQTermChange (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
        (mixedQZh q ε N Jz) (mixedQZI P q ε N U) ((Anat : ℤ) + n))).card : ℝ) ≤
      (mixedQZI P q ε N U : ℝ) * ((((⌊CR * (3 * X) ^ P.natDegree⌋₊ +
        COst.q mixedZeckA (mixedQZh q ε N Jz)) /
          COst.q mixedZeckA (mixedQZh q ε N Jz - 1) : ℕ) : ℝ) + 1) := by
    refine htcc.trans ?_
    show ((1 : ℕ) : ℝ) * _ ≤ _
    rw [Nat.cast_one, one_mul]
  have hTQ : X ^ P.natDegree * Y ^ (-(1 / 100 : ℝ)) <
      (mixedQRadix q ε N : ℝ) ^ Jz * (mixedQRadix q ε N : ℝ) := by rw [← pow_succ]; exact hJzlt
  have E3 := mixedQ_tc_err htc' hquot (Nat.floor_le (by positivity)) hTQ hZb
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hX0 hY0 hQ0 (pow_pos hQ0 Jz) (Nat.cast_nonneg _)
  have E3' : N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * (((Finset.range L).filter (fun n : ℕ =>
      mixedQTermChange (mixedQPPI hP1 hq (mixedQCS υ hυ CA Lstar hCA hL) ε N m₁ hm₁)
        (mixedQZh q ε N Jz) (mixedQZI P q ε N U) ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      N ^ (mixedK 1 (P.natDegree + 1) : ℝ) * Zb *
        (2 * CR * 3 ^ P.natDegree * (mixedQRadix q ε N : ℝ) * Y ^ (1 / 100 : ℝ) + 5) / Y := by
    rw [mul_assoc (N ^ (mixedK 1 (P.natDegree + 1) : ℝ)) Zb]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left E3 (by positivity)) hY0.le
  have E4 : dif / Y ≤ 1 / Y := div_le_div_of_nonneg_right hdif hY0.le
  have e : ∀ a b : ℝ, 2 * (a + b) / Y = 2 * a / Y + 2 * b / Y := fun a b => by ring
  rw [e]
  linarith

end GelfondSarnak.LocalLaws
