import GelfondSarnak.LocalLaws.BergmanCmpBin

/-!
# Links between the cells, the digit windows and the frequencies

Paper, `pisot-laws.tex`, proof of Lemma `cllt:bgcompare`:

* `bgcl_bits_fibWord`: the digit list of the cell word of `v` on `[h − 2R, h)` is the window of
  the Zeckendorf digits of `v` read downwards from `h − 1`;
* `bgcl_bits_restr`, `bgcl_sheetDown`: the digit list of a restricted cell word is a sublist,
  and the sheet obtained going down `d` levels is `bgSheetRec` of the first `d` digits;
* `bgcl_A_iterate_fibP`: the level map moves the point `φ^{−h}(v, v/φ)/5` to level `h − d`;
* `bgcl_phase`: a product of characters at these points is `e(ω v)` with `ω = (a + bφ)/5`,
  where `a, b` are explicit Fibonacci combinations of the frequencies; `bgcl_phase_ne` and
  `bgcl_b_ne`: for a nonzero total frequency `b ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration UnitAddTorus
open scoped goldenRatio

/-! ## Digit lists of the cells -/

/-- Paper: `cllt:fibonacci-cells`, the cell word of `v` read as a window: the digit list of
`fibWordOf (h − 2R) h v` is the window of the digits `bgZeck v (h − 1 − p)`, `p < 2R`. -/
theorem bgcl_bits_fibWord {lo h R : ℕ} (hR : h - lo = 2 * R) (hlo : lo < h) (v : ℕ) :
    bgcBits (fibWordOf lo h v) lo h = bgcZWin v (h - 1) R := by
  unfold bgcBits bgcZWin
  rw [hR]
  refine List.map_congr_left fun p hp => ?_
  rw [List.mem_range] at hp
  have h1 : lo ≤ h - 1 - p ∧ h - 1 - p < h := ⟨by omega, by omega⟩
  unfold fibWordOf fibDigit bgZeck
  rw [if_pos h1, show h - 1 - p = h - 1 - p from rfl]
  by_cases hm : h - 1 - p ∈ Nat.zeckendorf v
  · simp [hm]
  · simp [hm]

/-- The digit list of a restricted word is the corresponding sublist. -/
theorem bgcl_bits_restr {W : ℕ → ℕ} {a h a' h' : ℕ} (h1 : a ≤ a') (h2 : a' ≤ h') (h3 : h' ≤ h) :
    bgcBits (bgcRestr W a' h') a' h' = ((bgcBits W a h).drop (h - h')).take (h' - a') := by
  apply List.ext_getElem
  · simp [bgcBits_length]; omega
  · intro p hp1 hp2
    simp only [bgcBits, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    rw [bgcBits_length] at hp1
    unfold bgcRestr
    rw [if_pos ⟨by omega, by omega⟩, show h - 1 - (h - h' + p) = h' - 1 - p by omega]

/-- Paper: (cllt:bgsheet), going down: the sheet `d` levels below the top `h` is
`bgSheetRec` of the first `d` digits of the cell word. -/
theorem bgcl_sheetDown {W : ℕ → ℕ} {a h : ℕ} (hW : ∀ i, W i ≤ 1) (σ : ZMod 5) {d : ℕ}
    (hd : d ≤ h - a) : bgcSheetDown W h σ d = bgSheetRec σ ((bgcBits W a h).take d) := by
  induction d with
  | zero => simp [bgcSheetDown, bgSheetRec]
  | succ d ih =>
    have hlen : d < (bgcBits W a h).length := by rw [bgcBits_length]; omega
    rw [List.take_succ, List.getElem?_eq_getElem hlen, Option.toList_some,
      bgc_sheetRec_append, ← ih (by omega)]
    simp only [bgSheetRec, bgcSheetDown, bgcBits, List.getElem_map, List.getElem_range]
    congr 1
    have hw := hW (h - 1 - d)
    interval_cases hwd : W (h - 1 - d) <;> simp [bgBit]

/-! ## The level map on the points `fibP` -/

theorem bgcl_A_fibP (h : ℕ) (v : ℝ) :
    bgcA (fun i => fibP (h + 1) v i / 5) = fun i => fibP h v i / 5 := by
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hinv : (1 : ℝ) + φ⁻¹ = φ := by rw [bgch_inv_phi]; ring
  funext i
  fin_cases i
  · simp only [bgcA, fibP, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    have e1 : φ ^ (-((h + 1 : ℕ) : ℤ) - 1) = φ ^ (-((h + 1 : ℕ) : ℤ)) * φ⁻¹ := by
      rw [zpow_sub₀ hφ, zpow_one, div_eq_mul_inv]
    have e2 : φ ^ (-((h + 1 : ℕ) : ℤ)) * φ = φ ^ (-(h : ℤ)) := by
      rw [← zpow_add_one₀ hφ]; congr 1; push_cast; ring
    rw [e1, ← e2]
    calc φ ^ (-((h + 1 : ℕ) : ℤ)) * v / 5 + φ ^ (-((h + 1 : ℕ) : ℤ)) * φ⁻¹ * v / 5 =
        φ ^ (-((h + 1 : ℕ) : ℤ)) * (1 + φ⁻¹) * v / 5 := by ring
      _ = _ := by rw [hinv]
  · simp only [bgcA, fibP, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    congr 2
    push_cast; ring_nf

theorem bgcl_A_iterate_fibP {h d : ℕ} (hd : d ≤ h) (v : ℝ) :
    bgcA^[d] (fun i => fibP h v i / 5) = fun i => fibP (h - d) v i / 5 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    rw [show h - d = (h - (d + 1)) + 1 by omega, bgcl_A_fibP]

theorem bgcl_AT_fibP {h d : ℕ} (hd : d ≤ h) (v : ℝ) :
    bgcAT^[d] (bgcProj fun i => fibP h v i / 5) = bgcProj fun i => fibP (h - d) v i / 5 := by
  rw [bgcAT_iterate_proj, bgcl_A_iterate_fibP hd]

/-! ## Frequencies in `ℤ[φ]` -/

/-- `φ^{−n} = (−1)^n (F_{n+1} − F_n φ)`. -/
theorem bgcl_zpow_neg (n : ℕ) :
    φ ^ (-(n : ℤ)) = (-1) ^ n * ((Nat.fib (n + 1) : ℝ) - Nat.fib n * φ) := by
  rw [mul_comm (Nat.fib n : ℝ) φ, Real.fib_succ_sub_goldenRatio_mul_fib, zpow_neg, zpow_natCast,
    ← inv_pow, Real.inv_goldenRatio, neg_pow]

/-- The rational part `a` of the frequency `k₀ φ^{−h} + k₁ φ^{−h−1}`. -/
def bgcFa (h : ℕ) (k : Fin 2 → ℤ) : ℤ :=
  (-1) ^ h * (k 0 * Nat.fib (h + 1) - k 1 * Nat.fib (h + 2))

/-- The `φ`-part `b` of the frequency `k₀ φ^{−h} + k₁ φ^{−h−1}`. -/
def bgcFb (h : ℕ) (k : Fin 2 → ℤ) : ℤ :=
  (-1) ^ h * (k 1 * Nat.fib (h + 1) - k 0 * Nat.fib h)

theorem bgcl_freq (h : ℕ) (k : Fin 2 → ℤ) :
    (k 0 : ℝ) * φ ^ (-(h : ℤ)) + (k 1 : ℝ) * φ ^ (-(h : ℤ) - 1) =
      (bgcFa h k : ℝ) + (bgcFb h k : ℝ) * φ := by
  have e1 : (-(h : ℤ) - 1) = -((h + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, bgcl_zpow_neg, bgcl_zpow_neg]
  unfold bgcFa bgcFb
  push_cast
  rw [Nat.fib_add_two]
  push_cast
  ring

theorem bgcl_fib_le (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ φ ^ n := by
  have h := Real.goldenRatio_mul_fib_succ_add_fib n
  have h0 : (0 : ℝ) ≤ Nat.fib n := Nat.cast_nonneg _
  have h1 : (Nat.fib (n + 1) : ℝ) ≤ φ * Nat.fib (n + 1) := by
    have := Real.one_lt_goldenRatio
    have : (0 : ℝ) ≤ Nat.fib (n + 1) := Nat.cast_nonneg _
    nlinarith
  rw [pow_succ'] at h
  have hφ := Real.goldenRatio_pos
  have : φ * Nat.fib (n + 1) ≤ φ * φ ^ n := by linarith
  have := le_of_mul_le_mul_left this hφ
  linarith

theorem bgcl_Fb_abs {h : ℕ} {k : Fin 2 → ℤ} {K : ℝ} (hk : ∀ i, |(k i : ℝ)| ≤ K) :
    |(bgcFb h k : ℝ)| ≤ K * φ ^ (h + 1) := by
  unfold bgcFb
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hF : (Nat.fib (h + 1) : ℝ) + Nat.fib h ≤ φ ^ (h + 1) := by
    have := bgcl_fib_le (h + 1)
    rw [Nat.fib_add_two] at this; push_cast at this; linarith
  have h0 : (0 : ℝ) ≤ Nat.fib h := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ Nat.fib (h + 1) := Nat.cast_nonneg _
  have hK : 0 ≤ K := (abs_nonneg _).trans (hk 0)
  calc |(k 1 : ℝ) * Nat.fib (h + 1) - k 0 * Nat.fib h| ≤
      |(k 1 : ℝ)| * Nat.fib (h + 1) + |(k 0 : ℝ)| * Nat.fib h := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
    _ ≤ K * Nat.fib (h + 1) + K * Nat.fib h := by
        gcongr
        · exact hk 1
        · exact hk 0
    _ = K * (Nat.fib (h + 1) + Nat.fib h) := by ring
    _ ≤ K * φ ^ (h + 1) := by gcongr

theorem bgcl_freq_abs {h : ℕ} {k : Fin 2 → ℤ} {K : ℝ} (hk : ∀ i, |(k i : ℝ)| ≤ K) :
    |(k 0 : ℝ) * φ ^ (-(h : ℤ)) + (k 1 : ℝ) * φ ^ (-(h : ℤ) - 1)| ≤ 2 * K * φ ^ (-(h : ℤ)) := by
  have hφ := Real.goldenRatio_pos
  have h1 : φ ^ (-(h : ℤ) - 1) ≤ φ ^ (-(h : ℤ)) :=
    zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
  have p0 : 0 < φ ^ (-(h : ℤ)) := zpow_pos hφ _
  have p1 : 0 < φ ^ (-(h : ℤ) - 1) := zpow_pos hφ _
  calc _ ≤ |(k 0 : ℝ)| * φ ^ (-(h : ℤ)) + |(k 1 : ℝ)| * φ ^ (-(h : ℤ) - 1) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos p0, abs_of_pos p1]
    _ ≤ K * φ ^ (-(h : ℤ)) + K * φ ^ (-(h : ℤ)) := by
        have a1 := mul_le_mul_of_nonneg_right (hk 0) p0.le
        have a2 := (mul_le_mul_of_nonneg_right (hk 1) p1.le).trans
          (mul_le_mul_of_nonneg_left h1 ((abs_nonneg _).trans (hk 0)))
        linarith
    _ = 2 * K * φ ^ (-(h : ℤ)) := by ring

/-- The transpose identity `⟨k, A y⟩ = ⟨A k, y⟩` (the matrix `A` is symmetric). -/
theorem bgcl_A_transpose (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    ∑ i, (k i : ℝ) * bgcA y i = ∑ i, (bgcAZ k i : ℝ) * y i := by
  simp only [Fin.sum_univ_two, bgcA, bgcAZ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  push_cast; ring

theorem bgcl_A_transpose_iter (d : ℕ) (k : Fin 2 → ℤ) (y : Fin 2 → ℝ) :
    ∑ i, (k i : ℝ) * (bgcA^[d] y) i = ∑ i, ((bgcAZ^[d] k) i : ℝ) * y i := by
  induction d generalizing k y with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', bgcl_A_transpose, ih, Function.iterate_succ_apply]

theorem bgcl_eR_sum {j : ℕ} (x : Fin j → ℝ) : ∏ l, eR (x l) = eR (∑ l, x l) := by
  unfold eR
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

/-- Paper: `cllt:bgcompare`, proof: a product of characters at the points of the sample is
`e(ω v)` with `ω = (a + bφ)/5`. -/
theorem bgcl_phase {j : ℕ} {h0 : ℕ} (d : Fin j → ℕ) (hd : ∀ l, d l ≤ h0) (k : Fin j → Fin 2 → ℤ)
    (v : ℝ) :
    ∏ l, mFourier (k l) (bgcAT^[d l] (bgcProj fun i => fibP h0 v i / 5)) =
      eR (((∑ l, (bgcFa (h0 - d l) (k l) : ℝ)) + (∑ l, (bgcFb (h0 - d l) (k l) : ℝ)) * φ) / 5 *
        v) := by
  have hl : ∀ l, mFourier (k l) (bgcAT^[d l] (bgcProj fun i => fibP h0 v i / 5)) =
      eR (((bgcFa (h0 - d l) (k l) : ℝ) + (bgcFb (h0 - d l) (k l) : ℝ) * φ) / 5 * v) := by
    intro l
    rw [bgcl_AT_fibP (hd l), bgct_mFourier_proj, ← bgcl_freq]
    congr 1
    simp only [Fin.sum_univ_two, fibP, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    ring
  simp only [hl]
  rw [bgcl_eR_sum]
  congr 1
  rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- The real frequency `a + bφ` is `φ^{−h₀−1} (κ₀ φ + κ₁)` for the total frequency
`κ = ∑_l A^{d_l} k_l`. -/
theorem bgcl_freq_total {j : ℕ} {h0 : ℕ} (d : Fin j → ℕ) (hd : ∀ l, d l ≤ h0)
    (k : Fin j → Fin 2 → ℤ) :
    (∑ l, (bgcFa (h0 - d l) (k l) : ℝ)) + (∑ l, (bgcFb (h0 - d l) (k l) : ℝ)) * φ =
      ∑ i, ((∑ l, bgcAZ^[d l] (k l)) i : ℝ) * fibP h0 1 i := by
  have hl : ∀ l, (bgcFa (h0 - d l) (k l) : ℝ) + (bgcFb (h0 - d l) (k l) : ℝ) * φ =
      ∑ i, ((bgcAZ^[d l] (k l)) i : ℝ) * fibP h0 1 i := by
    intro l
    rw [← bgcl_freq, ← bgcl_A_transpose_iter]
    have h5 : bgcA^[d l] (fibP h0 1) = fibP (h0 - d l) 1 := by
      have h6 := bgcl_A_iterate_fibP (hd l) 1
      have h7 := bgcA_iterate_smul (1 / 5) (d l) (fibP h0 1)
      have c : (fun i => fibP h0 1 i / 5) = (fun i => 1 / 5 * fibP h0 1 i) := by
        funext i; ring
      rw [c, h7] at h6
      funext i
      have a := congrFun h6 i
      linarith
    rw [h5]
    simp only [Fin.sum_univ_two, fibP, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_one]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  simp only [hl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp [Finset.sum_apply]

theorem bgcl_phase_ne {j : ℕ} {h0 : ℕ} (d : Fin j → ℕ) (hd : ∀ l, d l ≤ h0)
    (k : Fin j → Fin 2 → ℤ) (hκ : ∑ l, bgcAZ^[d l] (k l) ≠ 0) :
    (∑ l, (bgcFa (h0 - d l) (k l) : ℝ)) + (∑ l, (bgcFb (h0 - d l) (k l) : ℝ)) * φ ≠ 0 := by
  rw [bgcl_freq_total d hd]
  set κ := ∑ l, bgcAZ^[d l] (k l)
  simp only [Fin.sum_univ_two, fibP, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, mul_one]
  intro h
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have e : φ ^ (-(h0 : ℤ) - 1) * ((κ 0 : ℝ) * φ + κ 1) = 0 := by
    rw [← h, zpow_sub₀ hφ, zpow_one]
    field_simp
  rcases mul_eq_zero.mp e with h1 | h1
  · exact absurd h1 (zpow_ne_zero _ hφ)
  · apply hκ
    have h0' : κ 0 = 0 := by
      by_contra hne
      have hirr := Real.goldenRatio_irrational
      apply hirr
      refine ⟨(-(κ 1 : ℚ)) / κ 0, ?_⟩
      have hne' : (κ 0 : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast
      rw [div_eq_iff hne']
      linarith
    have h1' : κ 1 = 0 := by
      rw [h0'] at h1; push_cast at h1; exact_mod_cast (by linarith : (κ 1 : ℝ) = 0)
    funext i
    fin_cases i
    · exact h0'
    · exact h1'

/-- Paper: `cllt:bgcompare`, proof: for a nonzero total frequency and levels `h_l ≥ h_min`
with `2 j K φ^{−h_min} < 1`, the `φ`-part `b` of `ω` is nonzero. -/
theorem bgcl_b_ne {j : ℕ} {h0 hmin : ℕ} (d : Fin j → ℕ) (hd : ∀ l, d l ≤ h0)
    (hmin' : ∀ l, hmin ≤ h0 - d l) (k : Fin j → Fin 2 → ℤ) {K : ℝ}
    (hk : ∀ l i, |(k l i : ℝ)| ≤ K) (hsmall : 2 * j * K * φ ^ (-(hmin : ℤ)) < 1)
    (hκ : ∑ l, bgcAZ^[d l] (k l) ≠ 0) :
    ∑ l, bgcFb (h0 - d l) (k l) ≠ 0 := by
  intro hb
  have hne := bgcl_phase_ne d hd k hκ
  have hb' : (∑ l, (bgcFb (h0 - d l) (k l) : ℝ)) = 0 := by exact_mod_cast hb
  rw [hb', zero_mul, add_zero] at hne
  have hsum : (∑ l, (bgcFa (h0 - d l) (k l) : ℝ)) =
      ∑ l, ((k l 0 : ℝ) * φ ^ (-((h0 - d l : ℕ) : ℤ)) +
        (k l 1 : ℝ) * φ ^ (-((h0 - d l : ℕ) : ℤ) - 1)) := by
    rw [← sub_eq_zero]
    have := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) => bgcl_freq (h0 - d l) (k l)
    rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, hb', zero_mul, add_zero, sub_self]
  have habs : |(∑ l, (bgcFa (h0 - d l) (k l) : ℝ))| < 1 := by
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ l, |(k l 0 : ℝ) * φ ^ (-((h0 - d l : ℕ) : ℤ)) +
          (k l 1 : ℝ) * φ ^ (-((h0 - d l : ℕ) : ℤ) - 1)| ≤
        ∑ _l : Fin j, 2 * K * φ ^ (-(hmin : ℤ)) := by
          refine Finset.sum_le_sum fun l _ => (bgcl_freq_abs (hk l)).trans ?_
          have hK : 0 ≤ K := (abs_nonneg _).trans (hk l 0)
          gcongr
          · exact Real.one_lt_goldenRatio.le
          · have := hmin' l; omega
      _ = 2 * j * K * φ ^ (-(hmin : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < 1 := hsmall
  have hint : (∑ l, bgcFa (h0 - d l) (k l) : ℤ) = 0 := by
    have : |(∑ l, bgcFa (h0 - d l) (k l) : ℤ)| < 1 := by
      have : ((|(∑ l, bgcFa (h0 - d l) (k l) : ℤ)| : ℤ) : ℝ) < 1 := by push_cast; exact habs
      exact_mod_cast this
    exact Int.abs_lt_one_iff.mp this
  apply hne
  exact_mod_cast hint

theorem bgcl_b_abs {j : ℕ} {h0 : ℕ} (d : Fin j → ℕ) (k : Fin j → Fin 2 → ℤ) {K : ℝ}
    (hk : ∀ l i, |(k l i : ℝ)| ≤ K) :
    |((∑ l, bgcFb (h0 - d l) (k l) : ℤ) : ℝ)| ≤ j * K * φ ^ (h0 + 1) := by
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l, |(bgcFb (h0 - d l) (k l) : ℝ)| ≤ ∑ _l : Fin j, K * φ ^ (h0 + 1) := by
        refine Finset.sum_le_sum fun l _ => (bgcl_Fb_abs (hk l)).trans ?_
        have hK : 0 ≤ K := (abs_nonneg _).trans (hk l 0)
        gcongr
        · exact Real.one_lt_goldenRatio.le
        · omega
    _ = j * K * φ ^ (h0 + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end GelfondSarnak.LocalLaws
