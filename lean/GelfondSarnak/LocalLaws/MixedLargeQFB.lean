import GelfondSarnak.LocalLaws.MixedLargeQFA

/-!
# Mixed character bounds, case Q: the frame

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, Table
`cllt:upper-parameter-table` and `cllt:jointroot`.

* `mixedQF_root_ord`: at an ordinary upper window `u ≥ H_1 + 1`,
  `R_0^s |k · (Q^{-u}, 0)| ≤ N^{-6/10}` for `|k| ≤ N^υ`, `υ ≤ 1/10`
  (`R_0^s/Q^{H_1} = [1/4]^+/([3/4]^+[1/5]^+) ≤ Q N^{-7/10}` for `s ≥ 2`, `Q^{-H_1} ≤ N^{-3/4}` for
  `s = 1`);
* `mixedQF_root_zeck`: at a Zeckendorf upper window `r ≥ H_z + 1`,
  `R_0^s |k · b_{h_r}| ≤ 2 N^{0.76 s + υ} / q_{h_r} ≤ N^{-6/10}` (`q_{h_r} ≥ Q^r ≥ Q N^{s+3}`);
* `mixedQFrame_holds : MixedQFrameStatement`: the frame of case Q satisfies `MixedFrameOK`
  (`C₀ = 0`, `c_grid = 1/2`, `L_b = L_* + 1`) and the root sizes.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-! ## Root sizes -/

/-- The row of an ordinary coordinate: `k · (Q^{-u}, 0) = k_0 Q^{-u}`. -/
theorem mixedQF_cupRow_ord (Q u : ℕ) (k : Fin 2 → ℤ) :
    cupRow k (mixedsOV Q u) = (k 0 : ℝ) * ((Q : ℝ) ^ u)⁻¹ := by
  simp [cupRow, mixedsOV]

/-- `R_0^s Q^{-(H_1+1)} ≤ N^{-7/10}`. -/
theorem mixedQF_R0s_H1 {q s : ℕ} {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N) :
    (mixedQR0 q s ε N : ℝ) ^ s * ((mixedQRadix q ε N : ℝ) ^ (mixedQH1 q s ε N + 1))⁻¹ ≤
      N ^ (-(7 / 10 : ℝ)) := by
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  have hN1 : 1 < N := h.N_gt
  have hN0 : 0 < N := by linarith
  have hQ1 : 1 < Q := h.Q_gt
  have hQ0 : 0 < Q := by linarith
  have h34 := mixedQ_pow_exp_bounds hε (by norm_num : (0 : ℝ) < 3 / 4) h
  have h14 := mixedQ_pow_exp_bounds hε (by norm_num : (0 : ℝ) < 1 / 4) h
  have h15 := mixedQ_pow_exp_bounds hε (by norm_num : (0 : ℝ) < 1 / 5) h
  rw [← hQdef] at h34 h14 h15
  set e34 := mixedQExp q ε N (3 / 4) with he34
  set e14 := mixedQExp q ε N (1 / 4) with he14
  set e15 := mixedQExp q ε N (1 / 5) with he15
  by_cases hs1 : s = 1
  · subst hs1
    simp only [mixedQR0, mixedQH1, ite_true, Nat.cast_one, one_pow, one_mul]
    rw [← he34]
    have hle : N ^ (7 / 10 : ℝ) ≤ Q ^ (e34 + 1) := by
      calc N ^ (7 / 10 : ℝ) ≤ N ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
        _ ≤ Q ^ e34 := h34.1
        _ ≤ Q ^ (e34 + 1) := pow_le_pow_right₀ hQ1.le (by omega)
    rw [Real.rpow_neg hN0.le]
    exact inv_anti₀ (by positivity) hle
  · simp only [mixedQR0, mixedQH1, hs1, ite_false, Nat.cast_pow]
    rw [← hQdef, ← he34, ← he14, ← he15]
    have hm : e14 ≤ e34 := mixedQ_exp_mono hε (by norm_num) (by norm_num) h
    have hnat : (s + 1) * e34 + e15 - e14 + 1 + e14 = s * e34 + e34 + e15 + 1 := by
      have e : (s + 1) * e34 = s * e34 + e34 := by ring
      omega
    have hreal : Q ^ ((s + 1) * e34 + e15 - e14 + 1) * Q ^ e14 =
        (Q ^ e34) ^ s * (Q ^ e34 * Q ^ e15 * Q) := by
      rw [← pow_add, hnat, ← pow_mul, pow_add, pow_add, pow_add, pow_one, mul_comm e34 s]
      ring
    have hpos : 0 < Q ^ ((s + 1) * e34 + e15 - e14 + 1) := by positivity
    have hden : 0 < Q ^ e34 * Q ^ e15 * Q := by positivity
    have hval : (Q ^ e34) ^ s * (Q ^ ((s + 1) * e34 + e15 - e14 + 1))⁻¹ =
        Q ^ e14 * (Q ^ e34 * Q ^ e15 * Q)⁻¹ := by
      field_simp
      linear_combination hreal.symm
    rw [hval]
    have hdenN : 0 < N ^ (3 / 4 : ℝ) * N ^ (1 / 5 : ℝ) * Q := by positivity
    calc Q ^ e14 * (Q ^ e34 * Q ^ e15 * Q)⁻¹
        ≤ (Q * N ^ (1 / 4 : ℝ)) * (N ^ (3 / 4 : ℝ) * N ^ (1 / 5 : ℝ) * Q)⁻¹ := by
          refine mul_le_mul h14.2 (inv_anti₀ hdenN ?_) (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h34.1 h15.1 (by positivity)
            (by positivity)) hQ0.le
      _ = N ^ (1 / 4 : ℝ) * (N ^ (3 / 4 : ℝ) * N ^ (1 / 5 : ℝ))⁻¹ := by
          field_simp
      _ = N ^ (-(7 / 10 : ℝ)) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]
          norm_num

/-- Paper: `cllt:jointroot`, case Q, the ordinary upper windows: for `u ≥ H_1 + 1` and
`|k| ≤ N^υ`, `υ ≤ 1/10`: `R_0^s |k · (Q^{-u}, 0)| ≤ N^{-6/10}`. -/
theorem mixedQF_root_ord {q s : ℕ} {ε N υ : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N)
    (hυ : υ ≤ 1 / 10) {u : ℕ} (hu : mixedQH1 q s ε N + 1 ≤ u) (k : Fin 2 → ℤ)
    (hk : ∀ m, |(k m : ℝ)| ≤ N ^ υ) :
    (mixedQR0 q s ε N : ℝ) ^ s * |cupRow k (mixedsOV (mixedQRadix q ε N) u)| ≤
      N ^ (-(6 / 10 : ℝ)) := by
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  have hN1 : 1 < N := h.N_gt
  have hN0 : 0 < N := by linarith
  have hQ1 : 1 < Q := h.Q_gt
  have hQ0 : 0 < Q := by linarith
  rw [mixedQF_cupRow_ord, ← hQdef, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hQ0 u))]
  have hkey := mixedQF_R0s_H1 (s := s) hε h
  rw [← hQdef] at hkey
  have hinv : (Q ^ u)⁻¹ ≤ (Q ^ (mixedQH1 q s ε N + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hQ1.le hu)
  have hR0 : (0 : ℝ) ≤ (mixedQR0 q s ε N : ℝ) ^ s := by positivity
  have h7 : (mixedQR0 q s ε N : ℝ) ^ s * (Q ^ u)⁻¹ ≤ N ^ (-(7 / 10 : ℝ)) :=
    (mul_le_mul_of_nonneg_left hinv hR0).trans hkey
  calc (mixedQR0 q s ε N : ℝ) ^ s * (|(k 0 : ℝ)| * (Q ^ u)⁻¹)
      = |(k 0 : ℝ)| * ((mixedQR0 q s ε N : ℝ) ^ s * (Q ^ u)⁻¹) := by ring
    _ ≤ N ^ υ * N ^ (-(7 / 10 : ℝ)) :=
        mul_le_mul (hk 0) h7 (by positivity) (by positivity)
    _ = N ^ (υ + -(7 / 10 : ℝ)) := by rw [Real.rpow_add hN0]
    _ ≤ N ^ (-(6 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)

/-- Paper: `cllt:jointroot`, case Q, the Zeckendorf upper windows: for `r ≥ H_z + 1`,
`H_z = ⌈(s+3) log_Q N⌉`, and `|k| ≤ N^υ`, `υ ≤ 1/10`, `ε ≤ 1/100`:
`R_0^s |k · b_{h_r}| ≤ N^{-6/10}`. -/
theorem mixedQF_root_zeck {q s : ℕ} (hq : 2 ≤ q) {ε N υ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (h : MixedQScaleOK q ε N) (hυ : υ ≤ 1 / 10) {r : ℕ}
    (hr : mixedQHz q s ε N + 1 ≤ r) (k : Fin 2 → ℤ) (hk : ∀ m, |(k m : ℝ)| ≤ N ^ υ) :
    (mixedQR0 q s ε N : ℝ) ^ s *
        |cupRow k (bvec mixedZeckA (costcFirst mixedZeckA ((mixedQRadix q ε N : ℝ) ^ r)))| ≤
      N ^ (-(6 / 10 : ℝ)) := by
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  have hN1 : 1 < N := h.N_gt
  have hN0 : 0 < N := by linarith
  have hQ1 : 1 < Q := h.Q_gt
  have hQ0 : 0 < Q := by linarith
  have hQ2 : 2 ≤ Q := by
    have h1 : (1 : ℝ) < (mixedQRadix q ε N : ℝ) := h.Q_gt
    have : 1 < mixedQRadix q ε N := by exact_mod_cast h1
    have : 2 ≤ mixedQRadix q ε N := this
    rw [hQdef]; exact_mod_cast this
  set v := bvec mixedZeckA (costcFirst mixedZeckA (Q ^ r)) with hv
  have hQr : 1 < Q ^ r := one_lt_pow₀ hQ1 (by omega)
  have hqh : Q ^ r ≤ COst.q mixedZeckA (costcFirst mixedZeckA (Q ^ r)) :=
    (costl_first_bounds mixedZeckA_bounded hQr).2.1
  have hvn : ‖v‖ ≤ (Q ^ r)⁻¹ := by
    have h1 := cost_norm_bvec_le mixedZeckA_bounded (costcFirst mixedZeckA (Q ^ r))
    rw [one_div] at h1
    exact h1.trans (inv_anti₀ (by positivity) hqh)
  have hvm : ∀ m, |v m| ≤ (Q ^ r)⁻¹ := fun m => by
    have := norm_le_pi_norm v m
    rw [Real.norm_eq_abs] at this
    exact this.trans hvn
  have hrow : |cupRow k v| ≤ 2 * N ^ υ * (Q ^ r)⁻¹ := by
    have e : cupRow k v = (k 0 : ℝ) * v 0 + (k 1 : ℝ) * v 1 := by
      simp [cupRow, Fin.sum_univ_two]
    rw [e]
    have hpos : (0 : ℝ) ≤ (Q ^ r)⁻¹ := by positivity
    calc |(k 0 : ℝ) * v 0 + (k 1 : ℝ) * v 1| ≤ |(k 0 : ℝ) * v 0| + |(k 1 : ℝ) * v 1| :=
          abs_add_le _ _
      _ = |(k 0 : ℝ)| * |v 0| + |(k 1 : ℝ)| * |v 1| := by rw [abs_mul, abs_mul]
      _ ≤ N ^ υ * (Q ^ r)⁻¹ + N ^ υ * (Q ^ r)⁻¹ := by
          gcongr
          · exact hk 0
          · exact hvm 0
          · exact hk 1
          · exact hvm 1
      _ = 2 * N ^ υ * (Q ^ r)⁻¹ := by ring
  -- `Q^r ≥ N^{s+3} Q`
  have hHz := (mixedQ_pow_exp_bounds hε (by positivity : (0 : ℝ) < (s : ℝ) + 3) h).1
  rw [← hQdef] at hHz
  have hQrN : N ^ ((s : ℝ) + 3) * Q ≤ Q ^ r := by
    calc N ^ ((s : ℝ) + 3) * Q ≤ Q ^ mixedQHz q s ε N * Q :=
          mul_le_mul_of_nonneg_right hHz hQ0.le
      _ = Q ^ (mixedQHz q s ε N + 1) := by rw [pow_succ]
      _ ≤ Q ^ r := pow_le_pow_right₀ hQ1.le hr
  -- `R_0^s ≤ N^{0.76 s}`
  have hR0 : (mixedQR0 q s ε N : ℝ) ^ s ≤ N ^ ((76 / 100 : ℝ) * s) := by
    rw [Real.rpow_mul hN0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (mixedQ_R0_le hε hε1 h hq) s
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hNs : 0 < N ^ ((s : ℝ) + 3) := by positivity
  calc (mixedQR0 q s ε N : ℝ) ^ s * |cupRow k v|
      ≤ N ^ ((76 / 100 : ℝ) * s) * (2 * N ^ υ * (N ^ ((s : ℝ) + 3) * Q)⁻¹) := by
        refine mul_le_mul hR0 (hrow.trans ?_) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hQrN) (by positivity)
    _ = (2 / Q) * (N ^ ((76 / 100 : ℝ) * s) * N ^ υ * (N ^ ((s : ℝ) + 3))⁻¹) := by
        field_simp
    _ ≤ 1 * (N ^ ((76 / 100 : ℝ) * s) * N ^ υ * (N ^ ((s : ℝ) + 3))⁻¹) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one hQ0]; exact hQ2
    _ = N ^ ((76 / 100 : ℝ) * s + υ - ((s : ℝ) + 3)) := by
        rw [one_mul, Real.rpow_sub hN0, Real.rpow_add hN0 ((76 / 100 : ℝ) * s) υ]
        ring
    _ ≤ N ^ (-(6 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)

/-! ## The frame of case Q -/

/-- Paper: `cllt:mixed-translation`, case Q, and Table `cllt:upper-parameter-table` (rows
"Coordinates", "Bands and grids", "Position and height sets"), with `cllt:jointroot`: the frame of
case Q satisfies the hypotheses of `c:upper-tree` and its coordinates are small after the root
congruence. Constants: `C_A = max(1, 2C)` with `C` the constant of `c:ostrowski-directions` for
`a ≡ 1`, `ε₀ = 1/100`, and `N₀` from `mixedQ_scale` and `ε log_q N ≥ L_* + 1`. -/
theorem mixedQFrame_holds : MixedQFrameStatement := by
  intro q hq s hs ng hng1 hng2 Lstar hL
  obtain ⟨CZ, hCZ, hbandZ⟩ := mixedQF_band_zeck
  refine ⟨max 1 CZ, le_trans zero_le_one (le_max_left _ _), 1 / 100, by norm_num,
    fun ε hε hε1 => ?_⟩
  have hε1' : ε ≤ 1 / 100 := hε1.le
  have hεle1 : ε ≤ 1 := by linarith
  obtain ⟨Ns, hNs⟩ := mixedQ_scale hq hε 2 (by norm_num)
  refine ⟨max Ns ((q : ℝ) ^ ((Lstar + 1) / ε)), fun N hN => ?_⟩
  obtain ⟨hN1, hQ2, hqN⟩ := hNs N (le_trans (le_max_left _ _) hN)
  have hN0 : 0 < N := by linarith
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  have hQ1 : 1 < Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQn1 : 1 ≤ mixedQRadix q ε N := by
    have : (1 : ℝ) ≤ (mixedQRadix q ε N : ℝ) := hQ1.le
    exact_mod_cast this
  have h := mixedQ_scaleOK hq hε hN1 hQ1 hqN
  have hL0 : (0 : ℝ) ≤ Lstar := by
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  -- `ε log_q N ≥ L_* + 1`
  have hx : Lstar + 1 ≤ ε * Real.logb q N := by
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    have hq0 : (0 : ℝ) < q := by linarith
    have hNq : (q : ℝ) ^ ((Lstar + 1) / ε) ≤ N := le_trans (le_max_right _ _) hN
    have h1 : (Lstar + 1) / ε ≤ Real.logb q N := by
      have := (Real.logb_le_logb hq1 (by positivity) hN0).mpr hNq
      rwa [Real.logb_rpow hq0 hq1.ne'] at this
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at h2
  have hnZ := mixedQF_nZ_pos hε hεle1 h hL
  have hne : Nonempty (MixedQLab ng (mixedQnO q s Lstar ε N) (mixedQnZ q s Lstar ε N)) :=
    ⟨Sum.inr (⟨0, by omega⟩, ⟨0, hnZ⟩)⟩
  -- the heights
  have hOht : ∀ k : Fin (mixedQnO q s Lstar ε N),
      ((mixedQH1 q s ε N + 1 + k : ℕ) : ℝ) * Real.logb N Q ≤ Lstar + 1 := by
    intro k
    have hk := k.2
    unfold mixedQnO at hk
    exact mixedQF_ht_le hq hε hεle1 h hL0 (by omega)
  have hZht : ∀ k : Fin (mixedQnZ q s Lstar ε N),
      ((mixedQHz q s ε N + 1 + k : ℕ) : ℝ) * Real.logb N Q ≤ Lstar + 1 := by
    intro k
    have hk := k.2
    unfold mixedQnZ at hk
    exact mixedQF_ht_le hq hε hεle1 h hL0 (by omega)
  refine ⟨hne, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- the band hypothesis
    have hO := mixeds_band_ord (ng := ng) (Q := Q) (fun _ : Fin 1 => (0 : Fin 2))
      (fun a b _ => Subsingleton.elim a b) (fun _ => mixedQRadix q ε N)
      (fun _ => mixedQH1 q s ε N) (fun _ => mixedQnO q s Lstar ε N) hN1 (fun _ => hQn1)
      (fun _ k => hOht k)
    have hO' := mixeds_band_mono hO hN0.le hQ0.le (le_max_left 1 CZ) le_rfl
    have hZ := hbandZ ng (mixedQnZ q s Lstar ε N) (mixedQHz q s ε N) N Q (Lstar + 1) hN1 hQ1
      hZht
    have hZ' := mixeds_band_mono (mixeds_band_const hZ (1 : Fin 2)) hN0.le hQ0.le
      (le_max_right 1 CZ) le_rfl
    exact mixeds_band_sum hO' hZ' (fun _ _ => by decide)
  · -- the number of labels
    show (Fintype.card (MixedQLab ng (mixedQnO q s Lstar ε N) (mixedQnZ q s Lstar ε N)) : ℝ) ≤
      4 * (Lstar + 1) / ε + 40
    simp only [MixedQLab, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
      Fintype.card_fin, Finset.univ_unique, Finset.sum_singleton]
    have hJ : (mixedQJtop q Lstar ε N : ℝ) ≤ Lstar * Real.logb Q N + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hL0 (le_trans (by positivity) h.logb_ge))).le
    have hcnt := mixedQF_Lstar_logb_le hq hε hN1 hL0 hx
    rw [← hQdef] at hcnt
    have hnO : (mixedQnO q s Lstar ε N : ℝ) ≤ mixedQJtop q Lstar ε N :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    have hnZ' : (mixedQnZ q s Lstar ε N : ℝ) ≤ mixedQJtop q Lstar ε N :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    have hng : (ng : ℝ) ≤ 2 := by exact_mod_cast hng2
    have hng0 : (0 : ℝ) ≤ ng := Nat.cast_nonneg ng
    have e4 : 4 * (Lstar + 1) / ε = 4 * ((Lstar + 1) / ε) := by ring
    push_cast
    rw [e4]
    have hO0 : (0 : ℝ) ≤ mixedQnO q s Lstar ε N := Nat.cast_nonneg _
    have hZ0 : (0 : ℝ) ≤ mixedQnZ q s Lstar ε N := Nat.cast_nonneg _
    have h1 : (ng : ℝ) * mixedQnO q s Lstar ε N ≤ 2 * mixedQJtop q Lstar ε N :=
      mul_le_mul hng hnO hO0 (by norm_num)
    have h2 : (ng : ℝ) * mixedQnZ q s Lstar ε N ≤ 2 * mixedQJtop q Lstar ε N :=
      mul_le_mul hng hnZ' hZ0 (by norm_num)
    linarith
  · -- the grid denominators
    have hQ10 : Q ≤ Q ^ (10 : ℕ) := le_self_pow₀ hQ1.le (by norm_num)
    have h5 : Q ≤ Q ^ (5 : ℕ) := le_self_pow₀ hQ1.le (by norm_num)
    have h510 : Q ^ (5 : ℕ) ≤ Q ^ (10 : ℕ) := pow_le_pow_right₀ hQ1.le (by norm_num)
    have h1 : (1 : ℝ) ≤ Q ^ (10 : ℕ) := one_le_pow₀ hQ1.le
    intro b
    cases b with
    | inl x =>
      show (1 / 2 : ℝ) * Q ≤ Q ∧ Q ≤ 2 * Q ^ 10
      constructor <;> linarith
    | inr y =>
      show (1 / 2 : ℝ) * Q ≤ (⌈Q ^ (5 : ℕ)⌉₊ : ℝ) ∧ (⌈Q ^ (5 : ℕ)⌉₊ : ℝ) ≤ 2 * Q ^ 10
      have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Q ^ (5 : ℕ) by positivity)
      have hc' : Q ^ (5 : ℕ) ≤ (⌈Q ^ (5 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
      constructor <;> linarith
  · -- the root sizes
    intro υ _hυ0 hυ1 b k hk
    cases b with
    | inl x =>
      show (mixedQR0 q s ε N : ℝ) ^ s *
          |cupRow k (mixedsOV (mixedQRadix q ε N) (mixedQH1 q s ε N + 1 + x.2.2))| ≤ _
      exact mixedQF_root_ord hε h hυ1 (by omega) k hk
    | inr y =>
      show (mixedQR0 q s ε N : ℝ) ^ s *
          |cupRow k (bvec mixedZeckA (costcFirst mixedZeckA
            ((mixedQRadix q ε N : ℝ) ^ (mixedQHz q s ε N + 1 + y.2))))| ≤ _
      exact mixedQF_root_zeck hq hε hε1' h hυ1 (by omega) k hk

end GelfondSarnak.LocalLaws
