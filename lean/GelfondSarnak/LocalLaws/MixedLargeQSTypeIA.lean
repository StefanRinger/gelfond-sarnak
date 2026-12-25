import GelfondSarnak.LocalLaws.MixedLargeQSParams
import GelfondSarnak.LocalLaws.MixedLargeQSLongI

/-!
# Mixed character bounds, case Q, Type I: auxiliary lemmas of a long box

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q: the pieces of
the long-box representation that do not depend on the type.

* `mixedQ_window`: the top Zeckendorf window `J_z` with `Q^{J_z} ≤ T < Q^{J_z+1}` and the index
  conditions `MixedQIdxOK`, for `Q N^{s+3} ≤ T ≤ N^{L_*}`;
* `mixedQ_readings`: for multipliers `m_i = m₁ ≥ 1` and arguments `z ≥ A ≥ x₀`, the readings are
  the values, `R_i(z) ≤ C_R (m₁ z)^s`, and the readings increase;
* `mixedQ_gb_err`, `mixedQ_tc_err`: the error of the grid readings and of the high words.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- The top Zeckendorf window `J_z = ⌊log_Q T⌋` and the index conditions. -/
theorem mixedQ_window {q s : ℕ} {ε N Lstar T : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsc : MixedQScaleOK q ε N) (hQ2 : (2 : ℝ) < mixedQRadix q ε N)
    (hLs : 3 * ((s : ℝ) + 2) ≤ Lstar)
    (eHJ : (mixedQRadix q ε N : ℝ) * N ^ ((s : ℝ) + 3) ≤ T) (eJJ : T ≤ N ^ Lstar) :
    ∃ Jz : ℕ, MixedQIdxOK q s Lstar ε N Jz ∧ 1 ≤ Jz ∧ (mixedQRadix q ε N : ℝ) ^ Jz ≤ T ∧
      T < (mixedQRadix q ε N : ℝ) ^ (Jz + 1) := by
  have hN1 : 1 < N := hsc.N_gt
  have hQ1 : (1 : ℝ) < mixedQRadix q ε N := hsc.Q_gt
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hL0 : 0 ≤ Lstar := by linarith
  have hQN1 : 1 ≤ (mixedQRadix q ε N : ℝ) * N ^ ((s : ℝ) + 3) :=
    one_le_mul_of_one_le_of_one_le hQ1.le (Real.one_le_rpow hN1.le (by positivity))
  have hT1 : 1 ≤ T := hQN1.trans eHJ
  obtain ⟨hJz1, hJz2⟩ := mixedQ_Jz_spec hQ1 hT1
  refine ⟨⌊Real.logb (mixedQRadix q ε N : ℝ) T⌋₊, ?_, ?_, hJz1, hJz2⟩
  · have hHzle : (mixedQRadix q ε N : ℝ) ^ mixedQHz q s ε N ≤
        (mixedQRadix q ε N : ℝ) * N ^ ((s : ℝ) + 3) := mixedQ_pow_exp_le hε (by positivity) hsc
    have hJtop : N ^ Lstar ≤ (mixedQRadix q ε N : ℝ) ^ mixedQJtop q Lstar ε N :=
      mixedQ_pow_exp_ge hε hL0 hsc
    have hHJ : mixedQHz q s ε N ≤ ⌊Real.logb (mixedQRadix q ε N : ℝ) T⌋₊ := by
      have h := lt_of_le_of_lt (hHzle.trans eHJ) hJz2
      have := (pow_lt_pow_iff_right₀ hQ1).mp h
      omega
    have hJJ : ⌊Real.logb (mixedQRadix q ε N : ℝ) T⌋₊ ≤ mixedQJtop q Lstar ε N :=
      mixedQ_pow_le_pow_iff hQ1 (hJz1.trans (eJJ.trans hJtop))
    have hHz1 : 1 ≤ mixedQHz q s ε N := mixedQ_exp_pos hε (by positivity) hsc
    have hW : 1 ≤ ⌊ε * Real.logb q N⌋₊ := by
      by_contra h
      have h0 : ⌊ε * Real.logb q N⌋₊ = 0 := by omega
      have := hQ1
      unfold mixedQRadix at this
      rw [h0, pow_zero] at this
      norm_num at this
    have hH1 : mixedQH1 q s ε N ≤ mixedQJtop q Lstar ε N := by
      have h1 := mixedQ_H1_le (q := q) (s := s) hε hsc
      have h1r : (mixedQH1 q s ε N : ℝ) ≤ ((s : ℝ) + 2) * ⌈2 / ε⌉₊ := by exact_mod_cast h1
      have h2 : (⌈2 / ε⌉₊ : ℝ) ≤ 3 / ε := by
        have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / ε by positivity)
        have h1e : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
        have e : 3 / ε = 2 / ε + 1 / ε := by ring
        linarith
      have h3 : Lstar / ε ≤ Lstar * Real.logb (mixedQRadix q ε N : ℝ) N := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hsc.logb_ge hL0
      have h4 : Lstar * Real.logb (mixedQRadix q ε N : ℝ) N ≤ mixedQJtop q Lstar ε N :=
        Nat.le_ceil _
      have h5 : ((s : ℝ) + 2) * (3 / ε) ≤ Lstar / ε := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hε]; linarith
      have h6 : ((s : ℝ) + 2) * ⌈2 / ε⌉₊ ≤ ((s : ℝ) + 2) * (3 / ε) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have : (mixedQH1 q s ε N : ℝ) ≤ mixedQJtop q Lstar ε N := by linarith
      exact_mod_cast this
    exact ⟨hW, hQ2, hH1, hHz1, hHJ, hJJ⟩
  · have hHzle : (mixedQRadix q ε N : ℝ) ^ mixedQHz q s ε N ≤
        (mixedQRadix q ε N : ℝ) * N ^ ((s : ℝ) + 3) := mixedQ_pow_exp_le hε (by positivity) hsc
    have h := lt_of_le_of_lt (hHzle.trans eHJ) hJz2
    have := (pow_lt_pow_iff_right₀ hQ1).mp h
    have hHz1 : 1 ≤ mixedQHz q s ε N := mixedQ_exp_pos hε (by positivity) hsc
    omega

/-- The readings of data with one multiplier `m₁ ≥ 1` at arguments `z ≥ A ≥ max(x₀, 1)`: they
are the values, bounded by `C_R (m₁ z)^s`, and increasing. -/
theorem mixedQ_readings {sh : MixedQShape} (pp : MixedQSPoly sh) (hP : IntValuedPos pp.P)
    (m₁ : ℕ) (hm₁ : 1 ≤ m₁) (hm : ∀ i, pp.mm i = (m₁ : ℤ)) {x₀ CR : ℝ}
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR pp.P.natDegree (csmp4A pp.P) (csmp4Bp pp.P) x ∧
      csmp2PolyR pp.P.natDegree (csmp4A pp.P) (csmp4Bp pp.P) x ≤
        csmp2PolyR pp.P.natDegree (csmp4A pp.P) (csmp4Bp pp.P) x')
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR pp.P.natDegree (csmp4A pp.P) (csmp4Bp pp.P) x| ≤
      CR * x ^ pp.P.natDegree)
    (A : ℤ) (hA : x₀ ≤ (A : ℝ)) (hA1 : (1 : ℝ) ≤ A) :
    (∀ i (z : ℤ), A ≤ z → ((mixedQVN pp i z : ℕ) : ℝ) = mixedQVR pp i z ∧
      mixedQVR pp i z ≤ CR * ((m₁ : ℝ) * z) ^ pp.P.natDegree) ∧
    ∀ i, Monotone (fun n : ℕ => mixedQVN pp i (A + n)) := by
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hmm : ∀ i, (pp.mm i : ℝ) = m₁ := fun i => by rw [hm i, Int.cast_natCast]
  have hx : ∀ z : ℤ, A ≤ z → x₀ ≤ (m₁ : ℝ) * z ∧ 1 ≤ (m₁ : ℝ) * z := by
    intro z hz
    have hzr : (A : ℝ) ≤ z := by exact_mod_cast hz
    constructor <;> nlinarith
  refine ⟨fun i z hz => ⟨?_, ?_⟩, fun i a b hab => ?_⟩
  · refine mixedQ_VN_eq pp hP i z ?_
    rw [mixedQVR_eq_R, hmm]
    exact (hRmono _ _ (hx z hz).1 le_rfl).1
  · rw [mixedQVR_eq_R, hmm]
    exact (le_abs_self _).trans (hCR _ (hx z hz).2)
  · show ⌊mixedQVR pp i ((A + a : ℤ) : ℝ)⌋₊ ≤ ⌊mixedQVR pp i ((A + b : ℤ) : ℝ)⌋₊
    apply Nat.floor_mono
    rw [mixedQVR_eq_R, mixedQVR_eq_R, hmm]
    have hab' : ((A + a : ℤ) : ℝ) ≤ ((A + b : ℤ) : ℝ) := by
      have hab2 : (a : ℤ) ≤ b := by exact_mod_cast hab
      exact_mod_cast (show A + (a : ℤ) ≤ A + b by omega)
    exact (hRmono _ _ (hx _ (by omega)).1
      (mul_le_mul_of_nonneg_left hab' (by positivity))).2

/-- The error of the grid readings: `2 · #bad/Y ≤ 4 n C (Q^{-4} + 2 Q^6 Y^{-min(κ, 1/2)})` for a
count `≤ n C 2Q (L/R + R L^{1−κ})`, `Q^5 ≤ R ≤ 2Q^5`, `1 ≤ L ≤ Y`. -/
theorem mixedQ_gb_err {gb nZ CA Q L R Y κ : ℝ}
    (hgb : gb ≤ nZ * (CA * (2 * Q) * (L / R + R * L ^ (1 - κ)))) (hnZ : 0 ≤ nZ) (hCA : 0 ≤ CA)
    (hQ : 0 < Q) (hL1 : 1 ≤ L) (hLY : L ≤ Y) (hR5 : Q ^ 5 ≤ R) (hR2 : R ≤ 2 * Q ^ 5) :
    2 * gb / Y ≤ 4 * nZ * CA * ((Q ^ 4)⁻¹ + 2 * Q ^ 6 * Y ^ (-min κ (1 / 2))) := by
  set κ' := min κ (1 / 2) with hκ'
  have hκ'1 : κ' ≤ 1 / 2 := min_le_right _ _
  have hκ'κ : κ' ≤ κ := min_le_left _ _
  have hY0 : 0 < Y := by linarith
  have hQ5 : 0 < Q ^ 5 := by positivity
  have hR0 : 0 < R := lt_of_lt_of_le hQ5 hR5
  have h1 : L / R ≤ Y / Q ^ 5 := div_le_div₀ hY0.le hLY hQ5 hR5
  have h2 : L ^ (1 - κ) ≤ Y ^ (1 - κ') :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)).trans
      (Real.rpow_le_rpow (by linarith) hLY (by linarith))
  have h3 : R * L ^ (1 - κ) ≤ 2 * Q ^ 5 * Y ^ (1 - κ') :=
    mul_le_mul hR2 h2 (by positivity) (by positivity)
  have h4 : Y ^ (1 - κ') = Y * Y ^ (-κ') := by
    rw [sub_eq_add_neg, Real.rpow_add hY0, Real.rpow_one]
  have h5 : gb ≤ nZ * (CA * (2 * Q) * (Y / Q ^ 5 + 2 * Q ^ 5 * (Y * Y ^ (-κ')))) := by
    rw [← h4]
    refine hgb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add h1 h3) (by positivity)) hnZ)
  have e : nZ * (CA * (2 * Q) * (Y / Q ^ 5 + 2 * Q ^ 5 * (Y * Y ^ (-κ')))) =
      (4 * nZ * CA * ((Q ^ 4)⁻¹ + 2 * Q ^ 6 * Y ^ (-κ'))) * Y / 2 := by
    field_simp; ring
  rw [e] at h5
  rw [div_le_iff₀ hY0]
  linarith

/-- The error of the high words: `#{high word changes} ≤ Z_b (2 C_R 3^s Q Y^{1/100} + 5)` from
`#changes ≤ Z((D + q)/q' + 1)`, `(D + q)/q' ≤ 2D/Q^{J} + 4`, `D ≤ C_R (3X)^s` and
`X^s Y^{-1/100} < Q^{J+1}`. -/
theorem mixedQ_tc_err {tc Z quot D QJ Q X Y CR Zb : ℝ} {s : ℕ}
    (htc : tc ≤ Z * (quot + 1)) (hquot : quot ≤ 2 * D / QJ + 4)
    (hD : D ≤ CR * (3 * X) ^ s) (hTQ : X ^ s * Y ^ (-(1 / 100 : ℝ)) < QJ * Q)
    (hZ : Z ≤ Zb) (hZ0 : 0 ≤ Z) (hD0 : 0 ≤ D) (hX : 0 < X) (hY : 0 < Y) (hQ : 0 < Q)
    (hQJ : 0 < QJ) (hquot0 : 0 ≤ quot) :
    tc ≤ Zb * (2 * CR * 3 ^ s * Q * Y ^ (1 / 100 : ℝ) + 5) := by
  have hXs : 0 < X ^ s := pow_pos hX s
  have hYm : 0 < Y ^ (-(1 / 100 : ℝ)) := Real.rpow_pos_of_pos hY _
  have hYp : Y ^ (-(1 / 100 : ℝ)) * Y ^ (1 / 100 : ℝ) = 1 := by
    rw [← Real.rpow_add hY]; norm_num
  have hCR : 0 ≤ CR := by
    by_contra h
    have : CR * (3 * X) ^ s < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) (by positivity)
    linarith
  -- `D / Q^J ≤ C_R 3^s Q Y^{1/100}`
  have h1 : D / QJ ≤ CR * 3 ^ s * Q * Y ^ (1 / 100 : ℝ) := by
    rw [div_le_iff₀ hQJ]
    have hT : X ^ s ≤ QJ * Q * Y ^ (1 / 100 : ℝ) := by
      have := mul_lt_mul_of_pos_right hTQ (Real.rpow_pos_of_pos hY (1 / 100 : ℝ))
      rw [mul_assoc, hYp, mul_one] at this
      exact this.le
    calc D ≤ CR * (3 * X) ^ s := hD
      _ = CR * 3 ^ s * X ^ s := by rw [mul_pow]; ring
      _ ≤ CR * 3 ^ s * (QJ * Q * Y ^ (1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = CR * 3 ^ s * Q * Y ^ (1 / 100 : ℝ) * QJ := by ring
  have h2 : quot + 1 ≤ 2 * CR * 3 ^ s * Q * Y ^ (1 / 100 : ℝ) + 5 := by
    have : 2 * D / QJ = 2 * (D / QJ) := by ring
    linarith
  have hq0 : 0 ≤ quot + 1 := by linarith
  calc tc ≤ Z * (quot + 1) := htc
    _ ≤ Zb * (2 * CR * 3 ^ s * Q * Y ^ (1 / 100 : ℝ) + 5) :=
        mul_le_mul hZ h2 hq0 (hZ0.trans hZ)

end GelfondSarnak.LocalLaws
