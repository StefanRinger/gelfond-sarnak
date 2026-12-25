import GelfondSarnak.LocalLaws.MixedLargeInterfaces

/-!
# Mixed character bounds, case Q: the parameters

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q: `Q = q^{W_1}`,
`W_1 = ⌊ε log_q N⌋`, `[a]^+ = Q^{⌈a log_Q N⌉}`, `R = [1/4]^+`, `R_1 = [3/4]^+`, the table of
`R_0`, `D_0`, `M_b = D_0 R_1`, `T_* = D_0 R`, `h_* = log_Q T_*`, `H_1 = log_Q M_b`, and
`T = ⌈Q^{10000}⌉`. "In particular `R_0 ≤ N^{0.76}`."

Elementary facts used by the local estimate of case Q:

* `mixedQ_radix_le`, `mixedQ_radix_ge`: `N^ε / q ≤ Q ≤ N^ε`;
* `mixedQ_scale`: for large `N`, `Q ≥ X_0` and `q ≤ N^{ε/2}`;
* `mixedQ_logb_ge`, `mixedQ_logb_le`: `1/ε ≤ log_Q N ≤ 2/ε`;
* `mixedQ_exp_pos`, `mixedQ_exp_le`, `mixedQ_exp_lt`: `1 ≤ ⌈a log_Q N⌉ ≤ ⌈2/ε⌉`;
* `mixedQ_hstar_pos`, `mixedQ_hstar_le`, `mixedQ_H1_le`: `1 ≤ h_* ≤ H_1 ≤ (s+2)⌈2/ε⌉`;
* `mixedQ_R0_le`: `R_0 ≤ N^{0.76}` for `ε ≤ 1/100`;
* `mixedQ_T_le`, `mixedQ_T_ge`, `mixedQ_T_lengths`: `1 ≤ T ≤ Q^{10001}`, `Q^{106} ≤ T` and
  `Q^{101} ≤ T`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-- `Q ≤ N^ε`. -/
theorem mixedQ_radix_le {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N) :
    (mixedQRadix q ε N : ℝ) ≤ N ^ ε := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by linarith
  set u : ℝ := ε * Real.logb (q : ℝ) N with hu
  have hu0 : 0 ≤ u := mul_nonneg hε.le (Real.logb_nonneg hq1 hN)
  have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
  have hNe : N ^ ε = (q : ℝ) ^ u := by
    rw [hu, mul_comm ε, Real.rpow_mul hq0.le, Real.rpow_logb hq0 hq1.ne' (by linarith)]
  unfold mixedQRadix
  rw [hNe, Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hq1.le hfl

/-- `q^{⌊ε log_q N⌋} ≥ N^ε / q` (copy of `mixedQRadix_ge`, file `MixedLargeBox.lean`). -/
theorem mixedQ_radix_ge {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N) :
    N ^ ε / q ≤ (mixedQRadix q ε N : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by linarith
  set u : ℝ := ε * Real.logb (q : ℝ) N with hu
  have hu0 : 0 ≤ u := mul_nonneg hε.le (Real.logb_nonneg hq1 hN)
  have hfl : u - 1 ≤ (⌊u⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one u]
  have hNe : N ^ ε = (q : ℝ) ^ u := by
    rw [hu, mul_comm ε, Real.rpow_mul hq0.le, Real.rpow_logb hq0 hq1.ne' (by linarith)]
  unfold mixedQRadix
  rw [hNe, Nat.cast_pow, ← Real.rpow_natCast, div_le_iff₀ hq0]
  calc (q : ℝ) ^ u = (q : ℝ) ^ (u - 1) * (q : ℝ) := by
        rw [Real.rpow_sub hq0, Real.rpow_one, div_mul_cancel₀ _ hq0.ne']
    _ ≤ (q : ℝ) ^ (⌊u⌋₊ : ℝ) * q :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1.le hfl) hq0.le

/-- For large `N`: `N > 1`, `Q ≥ X_0` and `q ≤ N^{ε/2}`. -/
theorem mixedQ_scale {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) (X₀ : ℝ) (hX₀ : 1 ≤ X₀) :
    ∃ Ns : ℝ, ∀ N, Ns ≤ N → 1 < N ∧ X₀ ≤ (mixedQRadix q ε N : ℝ) ∧
      (q : ℝ) ≤ N ^ (ε / 2) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by linarith
  refine ⟨max 2 (max (((q : ℝ) * X₀) ^ (1 / ε)) ((q : ℝ) ^ (2 / ε))), fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by linarith
  have hqX : 1 ≤ (q : ℝ) * X₀ := by nlinarith
  have hA : ((q : ℝ) * X₀) ^ (1 / ε) ≤ N := le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) hN
  have hB : (q : ℝ) ^ (2 / ε) ≤ N := le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) hN
  refine ⟨by linarith, ?_, ?_⟩
  · have h1 : (q : ℝ) * X₀ ≤ N ^ ε := by
      have := Real.rpow_le_rpow (by positivity) hA hε.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at this
    have h2 := mixedQ_radix_ge hq hε hN1
    rw [div_le_iff₀ hq0] at h2
    nlinarith
  · have := Real.rpow_le_rpow (by positivity) hB (by positivity : (0 : ℝ) ≤ ε / 2)
    rwa [← Real.rpow_mul hq0.le, show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one] at this

/-- `log_Q N ≥ 1/ε` (for `Q > 1`). -/
theorem mixedQ_logb_ge {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε) (hN : 1 < N)
    (hQ : 1 < (mixedQRadix q ε N : ℝ)) :
    1 / ε ≤ Real.logb (mixedQRadix q ε N : ℝ) N := by
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  have hQle := mixedQ_radix_le hq hε hN.le
  rw [← hQdef] at hQle
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ
  have h1 : Real.log Q ≤ ε * Real.log N := by
    have := Real.log_le_log (by linarith) hQle
    rwa [Real.log_rpow (by linarith)] at this
  rw [Real.logb, le_div_iff₀ hlogQ, one_div, inv_mul_le_iff₀ hε]
  linarith

/-- `log_Q N ≤ 2/ε` (for `q ≤ N^{ε/2}`). -/
theorem mixedQ_logb_le {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε) (hN : 1 < N)
    (hQ : 1 < (mixedQRadix q ε N : ℝ)) (hqN : (q : ℝ) ≤ N ^ (ε / 2)) :
    Real.logb (mixedQRadix q ε N : ℝ) N ≤ 2 / ε := by
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hQge := mixedQ_radix_ge hq hε hN.le
  rw [← hQdef] at hQge
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ
  have hN0 : 0 < N := by linarith
  have h2 : N ^ (ε / 2) ≤ Q := by
    have e : N ^ ε = N ^ (ε / 2) * N ^ (ε / 2) := by
      rw [← Real.rpow_add hN0]; ring_nf
    rw [e, div_le_iff₀ hq0] at hQge
    have hpos : 0 < N ^ (ε / 2) := Real.rpow_pos_of_pos hN0 _
    nlinarith
  have h1 : ε / 2 * Real.log N ≤ Real.log Q := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) h2
    rwa [Real.log_rpow hN0] at this
  rw [Real.logb, div_le_iff₀ hlogQ]
  have e : 2 / ε * (ε / 2 * Real.log N) = Real.log N := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / ε)
  rw [e] at h3
  linarith

/-- The common hypotheses on the scale: `N > 1`, `Q > 1`, `1/ε ≤ log_Q N ≤ 2/ε`. -/
structure MixedQScaleOK (q : ℕ) (ε N : ℝ) : Prop where
  N_gt : 1 < N
  Q_gt : 1 < (mixedQRadix q ε N : ℝ)
  logb_ge : 1 / ε ≤ Real.logb (mixedQRadix q ε N : ℝ) N
  logb_le : Real.logb (mixedQRadix q ε N : ℝ) N ≤ 2 / ε

theorem mixedQ_scaleOK {q : ℕ} (hq : 2 ≤ q) {ε N : ℝ} (hε : 0 < ε) (hN : 1 < N)
    (hQ : 1 < (mixedQRadix q ε N : ℝ)) (hqN : (q : ℝ) ≤ N ^ (ε / 2)) : MixedQScaleOK q ε N :=
  ⟨hN, hQ, mixedQ_logb_ge hq hε hN hQ, mixedQ_logb_le hq hε hN hQ hqN⟩

theorem mixedQ_exp_pos {q : ℕ} {ε N a : ℝ} (hε : 0 < ε) (ha : 0 < a) (h : MixedQScaleOK q ε N) :
    1 ≤ mixedQExp q ε N a := by
  unfold mixedQExp
  have : 0 < a * Real.logb (mixedQRadix q ε N : ℝ) N :=
    mul_pos ha (lt_of_lt_of_le (by positivity) h.logb_ge)
  exact Nat.one_le_iff_ne_zero.2 fun h0 => by
    rw [Nat.ceil_eq_zero] at h0; linarith

theorem mixedQ_exp_le {q : ℕ} {ε N a : ℝ} (hε : 0 < ε) (ha : 0 < a) (ha1 : a ≤ 1)
    (h : MixedQScaleOK q ε N) : mixedQExp q ε N a ≤ ⌈2 / ε⌉₊ := by
  unfold mixedQExp
  refine Nat.ceil_mono ?_
  have hl : 0 ≤ Real.logb (mixedQRadix q ε N : ℝ) N :=
    le_trans (by positivity) h.logb_ge
  calc a * Real.logb (mixedQRadix q ε N : ℝ) N ≤ 1 * Real.logb (mixedQRadix q ε N : ℝ) N :=
        mul_le_mul_of_nonneg_right ha1 hl
    _ ≤ 2 / ε := by rw [one_mul]; exact h.logb_le

theorem mixedQ_exp_lt {q : ℕ} {ε N a : ℝ} (hε : 0 < ε) (ha : 0 < a) (h : MixedQScaleOK q ε N) :
    (mixedQExp q ε N a : ℝ) < a * Real.logb (mixedQRadix q ε N : ℝ) N + 1 := by
  unfold mixedQExp
  exact Nat.ceil_lt_add_one (mul_nonneg ha.le (le_trans (by positivity) h.logb_ge))

theorem mixedQ_exp_mono {q : ℕ} {ε N a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : MixedQScaleOK q ε N) : mixedQExp q ε N a ≤ mixedQExp q ε N b := by
  unfold mixedQExp
  refine Nat.ceil_mono (mul_le_mul_of_nonneg_right hab ?_)
  exact le_trans (by positivity) h.logb_ge

/-- `1 ≤ h_*`. -/
theorem mixedQ_hstar_pos {q s : ℕ} (hs : 1 ≤ s) {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N) :
    1 ≤ mixedQHstar q s ε N := by
  unfold mixedQHstar
  split_ifs
  · exact mixedQ_exp_pos hε (by norm_num) h
  · have := mixedQ_exp_pos (a := 3 / 4) hε (by norm_num) h
    nlinarith

/-- `h_* ≤ H_1`. -/
theorem mixedQ_hstar_le {q s : ℕ} {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N) :
    mixedQHstar q s ε N ≤ mixedQH1 q s ε N := by
  have hm := mixedQ_exp_mono (a := 1 / 4) (b := 3 / 4) hε (by norm_num) (by norm_num) h
  unfold mixedQHstar mixedQH1
  split_ifs
  · exact hm
  · have : mixedQExp q ε N (1 / 4) ≤ (s + 1) * mixedQExp q ε N (3 / 4) + mixedQExp q ε N (1 / 5) :=
      le_trans hm (by nlinarith)
    have e : (s + 1) * mixedQExp q ε N (3 / 4) = s * mixedQExp q ε N (3 / 4) +
        mixedQExp q ε N (3 / 4) := by ring
    omega

/-- `H_1 ≤ (s+2) ⌈2/ε⌉`. -/
theorem mixedQ_H1_le {q s : ℕ} {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N) :
    mixedQH1 q s ε N ≤ (s + 2) * ⌈2 / ε⌉₊ := by
  have h34 := mixedQ_exp_le (a := 3 / 4) hε (by norm_num) (by norm_num) h
  have h15 := mixedQ_exp_le (a := 1 / 5) hε (by norm_num) (by norm_num) h
  unfold mixedQH1
  split_ifs
  · nlinarith
  · have : (s + 1) * mixedQExp q ε N (3 / 4) ≤ (s + 1) * ⌈2 / ε⌉₊ := Nat.mul_le_mul_left _ h34
    have e : (s + 2) * ⌈2 / ε⌉₊ = (s + 1) * ⌈2 / ε⌉₊ + ⌈2 / ε⌉₊ := by ring
    omega

/-- Paper: `cllt:mixed-translation`, case Q: "In particular `R_0 ≤ N^{0.76}`" (for
`ε ≤ 1/100`). -/
theorem mixedQ_R0_le {q s : ℕ} {ε N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (h : MixedQScaleOK q ε N) (hq : 2 ≤ q) :
    (mixedQR0 q s ε N : ℝ) ≤ N ^ (76 / 100 : ℝ) := by
  have hN1 : 1 ≤ N := h.N_gt.le
  have hN0 : 0 < N := by linarith
  unfold mixedQR0
  split_ifs
  · push_cast; exact Real.one_le_rpow hN1 (by norm_num)
  · set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
    have hQ1 : 1 < Q := h.Q_gt
    have hQ0 : 0 < Q := by linarith
    have hlt := mixedQ_exp_lt (a := 3 / 4) hε (by norm_num) h
    rw [← hQdef] at hlt
    have hQle := mixedQ_radix_le hq hε hN1
    rw [← hQdef] at hQle
    push_cast
    rw [← hQdef, ← Real.rpow_natCast]
    calc Q ^ (mixedQExp q ε N (3 / 4) : ℝ) ≤ Q ^ (3 / 4 * Real.logb Q N + 1) :=
          Real.rpow_le_rpow_of_exponent_le hQ1.le hlt.le
      _ = N ^ (3 / 4 : ℝ) * Q := by
          rw [Real.rpow_add hQ0, Real.rpow_one, mul_comm (3 / 4 : ℝ), Real.rpow_mul hQ0.le,
            Real.rpow_logb hQ0 hQ1.ne' hN0]
      _ ≤ N ^ (3 / 4 : ℝ) * N ^ ε := mul_le_mul_of_nonneg_left hQle (by positivity)
      _ = N ^ (3 / 4 + ε) := by rw [Real.rpow_add hN0]
      _ ≤ N ^ (76 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- `T = ⌈Q^{10000}⌉`: `1 ≤ T ≤ Q^{10001}` for real `Q ≥ 2`. -/
theorem mixedQ_T_le {Q : ℝ} (hQ : 2 ≤ Q) : 1 ≤ costcT Q ∧ (costcT Q : ℝ) ≤ Q ^ (10001 : ℝ) := by
  have hQ0 : 0 < Q := by linarith
  have hx : 1 ≤ Q ^ (10000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  unfold costcT
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h => ?_, ?_⟩
  · have := Nat.le_ceil (Q ^ (10000 : ℝ)); rw [h, Nat.cast_zero] at this; linarith
  · have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Q ^ (10000 : ℝ))
    rw [show (10001 : ℝ) = 10000 + 1 by norm_num, Real.rpow_add hQ0, Real.rpow_one]
    nlinarith

/-- `Q^{10000} ≤ T` for natural `Q`. -/
theorem mixedQ_T_ge (Q : ℕ) : Q ^ 10000 ≤ costcT (Q : ℝ) := by
  unfold costcT
  have : ((Q ^ 10000 : ℕ) : ℝ) ≤ (Q : ℝ) ^ (10000 : ℝ) := by
    rw [show (10000 : ℝ) = ((10000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; rfl
  exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))

/-- The length conditions of the lower contraction: `Q^6 Q^{100} ≤ T` and
`(a + 2) Q^{100} ≤ T` for `a + 2 ≤ Q`. -/
theorem mixedQ_T_lengths {Q a : ℕ} (hQ : 1 ≤ Q) (ha : a + 2 ≤ Q) :
    Q ^ 6 * Q ^ 100 ≤ costcT (Q : ℝ) ∧ (a + 2) * Q ^ 100 ≤ costcT (Q : ℝ) := by
  have hT := mixedQ_T_ge Q
  constructor
  · calc Q ^ 6 * Q ^ 100 = Q ^ 106 := by ring
      _ ≤ Q ^ 10000 := Nat.pow_le_pow_right hQ (by norm_num)
      _ ≤ _ := hT
  · calc (a + 2) * Q ^ 100 ≤ Q * Q ^ 100 := Nat.mul_le_mul_right _ ha
      _ = Q ^ 101 := by ring
      _ ≤ Q ^ 10000 := Nat.pow_le_pow_right hQ (by norm_num)
      _ ≤ _ := hT

end GelfondSarnak.LocalLaws
