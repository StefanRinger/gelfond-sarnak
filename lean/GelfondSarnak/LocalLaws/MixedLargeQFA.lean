import GelfondSarnak.LocalLaws.MixedLargeQSZDefs
import GelfondSarnak.LocalLaws.MixedLargeQSRoot
import GelfondSarnak.LocalLaws.MixedLargeSFrame

/-!
# Mixed character bounds, case Q: the frame, bands and scale facts

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, and Table
`cllt:upper-parameter-table` (rows "Coordinates", "Bands and grids"): "Within a band the exact
real transition is the Fibonacci matrix … or `Q_a^{h'-h} Id`. Row sums are at most twice the
endpoint scale ratio."

* `mixedQF_band_zeck`: the band hypothesis of the Zeckendorf family of case Q (labels `(i, k)`,
  window `r = H + 1 + k`, coordinate `b_{h_r}`, `h_r` the first index with `q_{h_r} ≥ Q^r`,
  height `r log_N Q`), with `C₀ = 0` and a constant `C_A` depending on nothing (a copy of the
  argument of `PisotNumeration.COst.costl_band` for the radix `Q = q^{⌊ε log_q N⌋}` and the heights
  `r log_N Q` in place of `ε r`);
* `mixedQF_logb_mul`, `mixedQF_logbNQ_le`: `log_Q N · log_N Q = 1`, `log_N Q ≤ 1`;
* `mixedQF_ht_le`: the heights of all windows up to `⌈L_* log_Q N⌉` are at most `L_* + 1`;
* `mixedQF_Lstar_logb_le`: `L_* log_Q N ≤ (L_* + 1)/ε` once `ε log_q N ≥ L_* + 1` (the label
  count);
* `mixedQF_nZ_pos`: there is at least one Zeckendorf upper window for `L_* ≥ s + 5`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-! ## The band hypothesis of the Zeckendorf family -/

/-- Paper: Table `cllt:upper-parameter-table`, row "Coordinates", case Q: "Within a band the
exact real transition is the Fibonacci matrix": the band hypothesis of the Zeckendorf upper
labels `(i, k)` of case Q (window `r = H + 1 + k`, coordinate `b_{h_r}` with `h_r` the first
index with `q_{h_r} ≥ Q^r`, height `r log_N Q`), with `C₀ = 0`. The band matrix comes from
`c:ostrowski-directions` (`cost_det_matrix`, `|M| ≤ C q_{h'}/q_h ≤ 2C Q^{r'-r}`). Copy of the
argument of `PisotNumeration.COst.costl_band` (radix `Q` and heights `r log_N Q` instead of `N^ε`,
`ε r`). -/
theorem mixedQF_band_zeck : ∃ CA : ℝ, 0 ≤ CA ∧ ∀ (ng nZ H : ℕ) (N Q Lb : ℝ), 1 < N → 1 < Q →
    (∀ k : Fin nZ, ((H + 1 + k : ℕ) : ℝ) * Real.logb N Q ≤ Lb) →
    CUpBandHypothesis (Prod.fst : Fin ng × Fin nZ → Fin ng) (fun _ => (0 : Fin 1))
      (fun b => ((H + 1 + b.2 : ℕ) : ℝ) * Real.logb N Q)
      (fun b => bvec mixedZeckA (costcFirst mixedZeckA (Q ^ (H + 1 + (b.2 : ℕ))))) N Q 0 CA
      Lb := by
  obtain ⟨C, hC, hdet⟩ := cost_det_matrix 1
  refine ⟨C * 2, by positivity, fun ng nZ H N Q Lb hN hQ1 hLb => ?_⟩
  classical
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 ≤ Real.logb N Q := Real.logb_nonneg hN hQ1.le
  refine ⟨fun b => ⟨mul_nonneg (Nat.cast_nonneg _) hlog, hLb b.2⟩, fun γ hγ i φ a' => ?_⟩
  intro band hex
  have hne : (univ.filter band).Nonempty := by
    obtain ⟨b, hb'⟩ := hex
    exact ⟨b, mem_filter.2 ⟨mem_univ _, hb'⟩⟩
  obtain ⟨b₀, hb₀, hmax⟩ := exists_max_image (univ.filter band)
    (fun b : Fin ng × Fin nZ => (b.2 : ℕ)) hne
  have hb₀' : band b₀ := (mem_filter.1 hb₀).2
  refine ⟨b₀, hb₀', fun b hbb => ?_⟩
  have hkk : (b.2 : ℕ) ≤ (b₀.2 : ℕ) := hmax b (mem_filter.2 ⟨mem_univ _, hbb⟩)
  have hrr : H + 1 + (b.2 : ℕ) ≤ H + 1 + (b₀.2 : ℕ) := by omega
  have hQr : 1 < Q ^ (H + 1 + (b.2 : ℕ)) := one_lt_pow₀ hQ1 (by omega)
  have hQrr : Q ^ (H + 1 + (b.2 : ℕ)) ≤ Q ^ (H + 1 + (b₀.2 : ℕ)) :=
    pow_le_pow_right₀ hQ1.le hrr
  have hhh := costl_first_mono mixedZeckA_bounded hQr hQrr
  obtain ⟨M, hMv, hMb⟩ := hdet mixedZeckA mixedZeckA_bounded _ _ hhh
  refine ⟨M, fun m n => ?_, ?_⟩
  · -- the size of the matrix
    have hb1 := costl_first_bounds mixedZeckA_bounded hQr
    have hb2 := costl_first_bounds mixedZeckA_bounded (lt_of_lt_of_le hQr hQrr)
    set h₁ := costcFirst mixedZeckA (Q ^ (H + 1 + (b.2 : ℕ))) with hh₁
    set h₂ := costcFirst mixedZeckA (Q ^ (H + 1 + (b₀.2 : ℕ))) with hh₂
    set d := H + 1 + (b₀.2 : ℕ) - (H + 1 + (b.2 : ℕ)) with hd
    have hq0 : (0 : ℝ) < q mixedZeckA h₁ := cost_q_pos_real mixedZeckA_bounded _
    have hrat : (q mixedZeckA h₂ : ℝ) / q mixedZeckA h₁ ≤ 2 * Q ^ d := by
      rw [div_le_iff₀ hq0]
      have e2 : (((1 : ℕ) : ℝ) + 1) = 2 := by norm_num
      have hsplit : Q ^ (H + 1 + (b₀.2 : ℕ)) = Q ^ d * Q ^ (H + 1 + (b.2 : ℕ)) := by
        rw [← pow_add, hd, Nat.sub_add_cancel hrr]
      calc (q mixedZeckA h₂ : ℝ) ≤ (((1 : ℕ) : ℝ) + 1) * Q ^ (H + 1 + (b₀.2 : ℕ)) := hb2.2.2
        _ = 2 * Q ^ d * Q ^ (H + 1 + (b.2 : ℕ)) := by rw [e2, hsplit, mul_assoc]
        _ ≤ 2 * Q ^ d * q mixedZeckA h₁ :=
            mul_le_mul_of_nonneg_left hb1.2.1 (by positivity)
    have hQN : Q ^ d ≤ N ^ (γ / 20) := by
      have hrp : Q ^ d = N ^ ((d : ℝ) * Real.logb N Q) := by
        rw [mul_comm, Real.rpow_mul hN0.le, Real.rpow_logb hN0 hN.ne' hQ0, Real.rpow_natCast]
      rw [hrp]
      refine Real.rpow_le_rpow_of_exponent_le hN.le ?_
      have h1 : ((H + 1 + (b₀.2 : ℕ) : ℕ) : ℝ) * Real.logb N Q ≤ a' + γ / 20 := hb₀'.2.2.2
      have h2 : a' ≤ ((H + 1 + (b.2 : ℕ) : ℕ) : ℝ) * Real.logb N Q := hbb.2.2.1
      rw [hd, Nat.cast_sub hrr, sub_mul]
      linarith
    calc |((M m n : ℤ) : ℝ)| ≤ C * q mixedZeckA h₂ / q mixedZeckA h₁ := hMb m n
      _ = C * ((q mixedZeckA h₂ : ℝ) / q mixedZeckA h₁) := by ring
      _ ≤ C * (2 * Q ^ d) := mul_le_mul_of_nonneg_left hrat hC.le
      _ ≤ C * (2 * N ^ (γ / 20)) := by gcongr
      _ = C * 2 * Q ^ (0 : ℝ) * N ^ (γ / 20) := by rw [Real.rpow_zero]; ring
  · -- the coordinates
    have := hMv 1
    simp only [one_smul] at this
    exact this

/-! ## Scale facts -/

/-- `log_Q N · log_N Q = 1` for `Q, N > 1`. -/
theorem mixedQF_logb_mul {N Q : ℝ} (hN : 1 < N) (hQ : 1 < Q) :
    Real.logb Q N * Real.logb N Q = 1 := by
  have h1 : 0 < Real.log N := Real.log_pos hN
  have h2 : 0 < Real.log Q := Real.log_pos hQ
  unfold Real.logb
  field_simp

/-- `log_N Q ≤ 1` for `0 < Q ≤ N`, `N > 1`. -/
theorem mixedQF_logbNQ_le {N Q : ℝ} (hN : 1 < N) (hQ0 : 0 < Q) (hQN : Q ≤ N) :
    Real.logb N Q ≤ 1 := by
  rw [← Real.logb_self_eq_one hN]
  exact (Real.logb_le_logb hN hQ0 (by linarith)).mpr hQN

/-- `Q ≤ N` for `ε ≤ 1`. -/
theorem mixedQF_radix_le_N {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 1 ≤ N) : (mixedQRadix q ε N : ℝ) ≤ N := by
  calc (mixedQRadix q ε N : ℝ) ≤ N ^ ε := mixedQ_radix_le hq hε hN
    _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN hε1
    _ = N := Real.rpow_one N

/-- Paper: `cllt:mixed-translation`, case Q, "All windows thereafter up to
`⌈L_* log_Q N⌉` … are upper windows": the height `u log_N Q` of every window `u ≤ ⌈L_* log_Q N⌉`
is at most `L_* + 1` (for `ε ≤ 1`). -/
theorem mixedQF_ht_le {q : ℕ} (hq : 2 ≤ q) {ε N Lstar : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : MixedQScaleOK q ε N) (hL : 0 ≤ Lstar) {u : ℕ} (hu : u ≤ mixedQJtop q Lstar ε N) :
    (u : ℝ) * Real.logb N (mixedQRadix q ε N) ≤ Lstar + 1 := by
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  have hN1 : 1 < N := h.N_gt
  have hQ1 : 1 < Q := h.Q_gt
  have hy0 : 0 ≤ Real.logb Q N := le_trans (by positivity) h.logb_ge
  have hl0 : 0 ≤ Real.logb N Q := Real.logb_nonneg hN1 hQ1.le
  have hl1 : Real.logb N Q ≤ 1 :=
    mixedQF_logbNQ_le hN1 (by linarith) (mixedQF_radix_le_N hq hε hε1 hN1.le)
  have hJ : (mixedQJtop q Lstar ε N : ℝ) ≤ Lstar * Real.logb Q N + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hL hy0)).le
  have hu' : (u : ℝ) ≤ Lstar * Real.logb Q N + 1 := (Nat.cast_le.mpr hu).trans hJ
  have hm := mixedQF_logb_mul hN1 hQ1
  calc (u : ℝ) * Real.logb N Q ≤ (Lstar * Real.logb Q N + 1) * Real.logb N Q :=
        mul_le_mul_of_nonneg_right hu' hl0
    _ = Lstar * (Real.logb Q N * Real.logb N Q) + Real.logb N Q := by ring
    _ ≤ Lstar + 1 := by rw [hm, mul_one]; linarith

/-- Paper: Table `cllt:upper-parameter-table`, row "Position and height sets", the label count:
`L_* log_Q N ≤ (L_* + 1)/ε` once `ε log_q N ≥ L_* + 1` (`Q = q^W`,
`W = ⌊ε log_q N⌋ > ε log_q N − 1`). -/
theorem mixedQF_Lstar_logb_le {q : ℕ} (hq : 2 ≤ q) {ε N Lstar : ℝ} (hε : 0 < ε) (hN : 1 < N)
    (hL : 0 ≤ Lstar) (hx : Lstar + 1 ≤ ε * Real.logb q N) :
    Lstar * Real.logb (mixedQRadix q ε N : ℝ) N ≤ (Lstar + 1) / ε := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlq : 0 < Real.log q := Real.log_pos hq1
  have hlN : 0 < Real.log N := Real.log_pos hN
  set x : ℝ := Real.logb q N with hxdef
  set W : ℕ := ⌊ε * x⌋₊ with hW
  have hεx : 1 ≤ ε * x := by linarith
  have hW1 : 1 ≤ W := Nat.le_floor (by rw [Nat.cast_one]; exact hεx)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
  have hWlt : ε * x < W + 1 := Nat.lt_floor_add_one (ε * x)
  have hQ : (mixedQRadix q ε N : ℝ) = (q : ℝ) ^ W := by
    unfold mixedQRadix; rw [Nat.cast_pow]
  have hy : Real.logb (mixedQRadix q ε N : ℝ) N = x / W := by
    rw [hQ, hxdef]
    unfold Real.logb
    rw [Real.log_pow]
    field_simp
  rw [hy, mul_div_assoc', div_le_div_iff₀ hW0 hε]
  have h1 : (Lstar + 1) * (ε * x - 1) ≤ (Lstar + 1) * W :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- For `L_* ≥ s + 5` there is a Zeckendorf upper window: `H_z < ⌈L_* log_Q N⌉`. -/
theorem mixedQF_nZ_pos {q s : ℕ} {ε N Lstar : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : MixedQScaleOK q ε N) (hL : (s : ℝ) + 5 ≤ Lstar) : 0 < mixedQnZ q s Lstar ε N := by
  unfold mixedQnZ mixedQJtop mixedQHz mixedQExp
  set y := Real.logb (mixedQRadix q ε N : ℝ) N with hy
  have hy1 : 1 ≤ y := le_trans (by rw [le_div_iff₀ hε]; linarith) h.logb_ge
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hle : ((s : ℝ) + 3) * y + 2 ≤ Lstar * y := by nlinarith
  have h2 := Nat.ceil_mono hle
  rw [Nat.ceil_add_ofNat (by positivity)] at h2
  omega

end GelfondSarnak.LocalLaws
