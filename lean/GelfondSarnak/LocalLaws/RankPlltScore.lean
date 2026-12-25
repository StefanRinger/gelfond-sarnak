import GelfondSarnak.LocalLaws.RankPlltOff
import GelfondSarnak.PisotNumeration.CRankDisp
import GelfondSarnak.PisotNumeration.CRankObj

/-!
# The score and its inner digits (`cllt:pllt`, Section "The common local inversion")

Paper, `appendices/pisot-laws.tex`: "The genuine input has zero high digits above
`h + O_{P,C₀}(1)`. The rank input has the same length bound because its positive eventual trace
weights satisfy `G_i ≍ β^i`; its terminal table is fixed and bounded. Hence in both cases
`z(v) = Y₁(v) + μ_+L + O(w)`."

`pllt_scoreInner`: for both scores, `|z(v) − ∑_{w ≤ i < h−w} a_i(v)| ≤ C_R w` for `v = P(n) + b`,
`1 ≤ n ≤ X`, `0 ≤ b ≤ C₀X^s`. For ranks the length bound comes from the displacement
(c:rank-displacement) (`crank_disp`): a nonzero digit at the place `i` forces
`cβ^i ≤ c Y(v) ≤ v + C`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-! ### Elementary facts -/

theorem sum_range_eq_of_vanish (f : ℕ → ℝ) {N M : ℕ} (hN : ∀ i, N ≤ i → f i = 0)
    (hM : ∀ i, M ≤ i → f i = 0) : ∑ i ∈ range N, f i = ∑ i ∈ range M, f i := by
  wlog h : N ≤ M generalizing N M
  · exact (this hM hN (by omega)).symm
  rw [← Finset.sum_range_add_sum_Ico _ h,
    Finset.sum_eq_zero (fun i hi => hN i (Finset.mem_Ico.1 hi).1), add_zero]

theorem inner_diff_le (f : ℕ → ℝ) {B : ℝ} {N h w c₁ : ℕ} (hw : 2 * w ≤ h)
    (hf0 : ∀ i, 0 ≤ f i) (hB : ∀ i, f i ≤ B) (hN : ∀ i, N ≤ i → f i = 0) (hNh : N ≤ h + c₁) :
    |∑ i ∈ range N, f i - ∑ i ∈ Ico w (h - w), f i| ≤ (2 * w + c₁) * B := by
  have hM : ∀ i, h + c₁ ≤ i → f i = 0 := fun i hi => hN i (by omega)
  rw [sum_range_eq_of_vanish f hN hM]
  have hsplit : ∑ i ∈ range (h + c₁), f i = ∑ i ∈ range w, f i + ∑ i ∈ Ico w (h - w), f i +
      ∑ i ∈ Ico (h - w) (h + c₁), f i := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega : w ≤ h - w),
      Finset.sum_range_add_sum_Ico _ (by omega : h - w ≤ h + c₁)]
  rw [hsplit]
  have h1 : ∑ i ∈ range w, f i ≤ w * B := by
    have := Finset.sum_le_card_nsmul (range w) f B fun i _ => hB i
    simpa using this
  have h2 : ∑ i ∈ Ico (h - w) (h + c₁), f i ≤ (w + c₁) * B := by
    have := Finset.sum_le_card_nsmul (Ico (h - w) (h + c₁)) f B fun i _ => hB i
    rw [Nat.card_Ico, show h + c₁ - (h - w) = w + c₁ by omega] at this
    simpa using this
  have h3 : 0 ≤ ∑ i ∈ range w, f i := Finset.sum_nonneg fun i _ => hf0 i
  have h4 : 0 ≤ ∑ i ∈ Ico (h - w) (h + c₁), f i := Finset.sum_nonneg fun i _ => hf0 i
  rw [abs_le]; constructor <;> linarith

theorem list_sum_eq_sum_getD : ∀ l : List ℕ,
    (l.sum : ℝ) = ∑ i ∈ range l.length, (l.getD i 0 : ℝ)
  | [] => by simp
  | a :: l => by
    rw [List.sum_cons, Nat.cast_add, list_sum_eq_sum_getD l, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem getD_reverse_mul_pow_le_hornerR {β : ℝ} (hβ : 0 ≤ β) (l : List ℕ) :
    ∀ i : ℕ, (l.reverse.getD i 0 : ℝ) * β ^ i ≤ hornerR β l := by
  induction l using List.reverseRecOn with
  | nil => intro i; simp
  | append_singleton l d ih =>
    intro i
    rw [hornerR_append, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have h0 : 0 ≤ hornerR β l := hornerR_nonneg hβ l
    cases i with
    | zero => simp only [List.getD_cons_zero, pow_zero, mul_one]; nlinarith
    | succ i =>
      simp only [List.getD_cons_succ]
      have := ih i
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      calc (l.reverse.getD i 0 : ℝ) * β ^ (i + 1) = β * ((l.reverse.getD i 0 : ℝ) * β ^ i) := by
            ring
        _ ≤ β * hornerR β l := mul_le_mul_of_nonneg_left this hβ
        _ ≤ β * hornerR β l + d := by linarith

theorem intEval_le_bound (P : Polynomial ℚ) {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (hnX : (n : ℝ) ≤ X) :
    (intEval P n : ℝ) ≤
      (∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * X ^ P.natDegree := by
  have h1 : (intEval P n : ℝ) ≤ ((P.eval (n : ℚ) : ℚ) : ℝ) := by
    unfold intEval; exact_mod_cast Int.floor_le _
  have h2 : ((P.eval (n : ℚ) : ℚ) : ℝ) =
      ∑ i ∈ range (P.natDegree + 1), (P.coeff i : ℝ) * (n : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
  rw [h2] at h1
  refine h1.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : (n : ℝ) ^ i ≤ X ^ P.natDegree :=
    (pow_le_pow_left₀ hn0 hnX i).trans (pow_le_pow_right₀ hX hi')
  calc (P.coeff i : ℝ) * (n : ℝ) ^ i ≤ |(P.coeff i : ℝ)| * (n : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hn0 i)
    _ ≤ |(P.coeff i : ℝ)| * X ^ P.natDegree := mul_le_mul_of_nonneg_left hp (abs_nonneg _)

theorem rpow_plawL {β X : ℝ} (hβ : 1 < β) (hX : 0 < X) (s : ℕ) :
    β ^ plawL β s X = X ^ s := by
  unfold plawL
  rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) (by linarith) hX,
    Real.rpow_natCast]

theorem plawL_ge {β : ℝ} (hβ : 1 < β) {s : ℕ} (hs : 1 ≤ s) (L₁ : ℝ) {X : ℝ}
    (hX : max 2 (β ^ L₁) ≤ X) : L₁ ≤ plawL β s X := by
  have h1 : β ^ L₁ ≤ X := le_trans (le_max_right _ _) hX
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have h2 : L₁ ≤ Real.logb β X := (Real.le_logb_iff_rpow_le hβ (by linarith)).2 h1
  have h3 : 0 ≤ Real.logb β X := Real.logb_nonneg hβ (by linarith)
  have h4 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  unfold plawL
  calc L₁ ≤ Real.logb β X := h2
    _ = 1 * Real.logb β X := (one_mul _).symm
    _ ≤ s * Real.logb β X := mul_le_mul_of_nonneg_right h4 h3

/-! ### The digit model of the two scores -/

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- Both scores: bounded digits, a nonzero digit at the place `i` only if `β^i ≤ K(v + 1)`, and
`z(v) = T(v) + ∑_{i < N} a_i(v)` for every `N` beyond the last nonzero digit, with a bounded
terminal term `T(v)` (`0` for genuine digits, `b_*(a(v), b(v))` for ranks). -/
theorem pllt_digit_model (hP : IsPisot β) {z : ℤ → ℤ} {a : ℕ → ℕ → ℕ} {c : ℝ}
    (hzd : PlltScoreDigits β z a c) :
    ∃ Bt K : ℝ, 0 ≤ Bt ∧ 0 ≤ K ∧ (∀ v : ℤ, v < 0 → z v = 0) ∧ ∀ v : ℕ,
      (∀ i, a v i ≤ ⌊β⌋₊) ∧ (∀ i, 1 ≤ a v i → β ^ i ≤ K * ((v : ℝ) + 1)) ∧
      ∃ T : ℝ, |T| ≤ Bt ∧ ∀ N : ℕ, (∀ i, N ≤ i → a v i = 0) →
        ((z v : ℤ) : ℝ) = T + ∑ i ∈ range N, (a v i : ℝ) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  rcases hzd with ⟨rfl, rfl, rfl⟩ | ⟨m, bstar, c', hm, hc', htr, rfl, rfl, rfl⟩
  · refine ⟨0, 1, le_rfl, zero_le_one, fun v hv => ?_, fun v => ⟨fun i => ?_, fun i hi => ?_, ?_⟩⟩
    · simp [pisotScore, not_le.2 hv]
    · exact digitAt_le hβ (Nat.cast_nonneg v) i
    · simp only at hi
      have hlt : i < topPlace β (v : ℝ) := by
        by_contra h
        have := digitAt_eq_zero (x := (v : ℝ)) hβ (not_lt.1 h)
        omega
      have := pow_le_of_lt_topPlace hlt
      linarith
    · refine ⟨0, by simp, fun N hN => ?_⟩
      have hval : ((pisotScore β 1 (v : ℤ) : ℤ) : ℝ) =
          ∑ i ∈ range (topPlace β (v : ℝ)), (digitAt β (v : ℝ) i : ℝ) := by
        simp [pisotScore, posDigitSum]
      rw [hval, zero_add]
      exact sum_range_eq_of_vanish _ (fun i hi => by
        rw [digitAt_eq_zero hβ hi]; simp) (fun i hi => by
          have := hN i hi; simp only at this; simp [this])
  · obtain ⟨i₀, htr'⟩ := htr
    obtain ⟨Cd, hCd0, hdisp⟩ := crank_disp hP c' htr'
    classical
    set capsF := (caps_finite hP).toFinset with hcapsF
    set Bt : ℝ := ∑ y ∈ capsF, ∑ b ∈ range (m y), |(bstar y b : ℝ)| with hBt
    have hBt0 : 0 ≤ Bt := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨Bt, (1 + Cd) / c', hBt0, by positivity, fun v hv => ?_, fun v => ?_⟩
    · simp [crankScore, not_le.2 hv]
    set o := crankObjOf β m v with hodef
    have ho : (crankObjs β m 1 (v + 1))[v]? = some o := crank_objOf_get hβ hm v
    have hmem : o ∈ crankObjs β m 1 (v + 1) := List.mem_of_getElem? ho
    obtain ⟨hlen, hlegal, hcap, hcopy⟩ := crank_mem (v + 1) 1 o hmem
    have hdig : ∀ i, rankDigitAt β m v i ≤ ⌊β⌋₊ := by
      intro i
      unfold rankDigitAt
      rw [← hodef, List.getD_eq_getElem?_getD]
      rcases h : o.1.reverse[i]? with _ | d
      · simp
      · have hd : d ∈ o.1 := List.mem_reverse.1 (List.mem_of_getElem? h)
        simpa using crank_digits_le hβ one_pos le_rfl hlegal d hd
    refine ⟨hdig, fun i hi => ?_, ?_⟩
    · have h1 : (rankDigitAt β m v i : ℝ) * β ^ i ≤ hornerR β o.1 :=
        getD_reverse_mul_pow_le_hornerR hβ0.le o.1 i
      have h2 : (1 : ℝ) ≤ rankDigitAt β m v i := by exact_mod_cast hi
      have h3 : β ^ i ≤ hornerR β o.1 := by
        have : 0 ≤ β ^ i := pow_nonneg hβ0.le i
        nlinarith
      have h4 := hdisp 1 (one_mem_caps β) (v + 1) v o ho
      have h5 : (c' : ℝ) * hornerR β o.1 ≤ v + Cd := by
        have := (abs_le.1 h4).1; linarith
      have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
      have h6 : hornerR β o.1 ≤ (1 + Cd) / c' * ((v : ℝ) + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc']
        nlinarith
      linarith
    · refine ⟨(bstar o.2.1 o.2.2 : ℝ), ?_, fun N hN => ?_⟩
      · have hy : o.2.1 ∈ capsF := by
          rw [hcapsF, Set.Finite.mem_toFinset, hcap]; exact ⟨o.1, hlegal, rfl⟩
        have hb : o.2.2 ∈ range (m o.2.1) := Finset.mem_range.2 hcopy
        calc |(bstar o.2.1 o.2.2 : ℝ)| ≤ ∑ b ∈ range (m o.2.1), |(bstar o.2.1 b : ℝ)| :=
              Finset.single_le_sum (f := fun b => |(bstar o.2.1 b : ℝ)|)
                (fun _ _ => abs_nonneg _) hb
          _ ≤ Bt := Finset.single_le_sum (f := fun y => ∑ b ∈ range (m y), |(bstar y b : ℝ)|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hy
      · have hval : ((crankScore β m bstar (v : ℤ) : ℤ) : ℝ) =
            (bstar o.2.1 o.2.2 : ℝ) + (o.1.reverse.sum : ℝ) := by
          have e1 : crankScore β m bstar (v : ℤ) = bstar o.2.1 o.2.2 + (o.1.sum : ℤ) := by
            simp only [crankScore, Nat.cast_nonneg, if_true, Int.toNat_natCast, crankObjScore] <;>
              rfl
          rw [e1, Int.cast_add, Int.cast_natCast, List.sum_reverse]
        rw [hval, list_sum_eq_sum_getD]
        congr 1
        refine sum_range_eq_of_vanish _ (fun i hi => ?_) (fun i hi => ?_)
        · rw [List.getD_eq_default _ _ hi]; simp
        · have := hN i hi
          unfold rankDigitAt at this
          rw [← hodef] at this
          rw [this]; simp

/-! ### The score against its inner digits -/

/-- Paper: `z(v) = Y₁(v) + μ_+L + O(w)`, i.e. `|z(v) − ∑_{w ≤ i < h−w} a_i(v)| ≤ C_R w` for
`v = P(n) + b`, `1 ≤ n ≤ X`, `0 ≤ b ≤ C₀X^s`. -/
theorem pllt_scoreInner (hP : IsPisot β) {z : ℤ → ℤ} {a : ℕ → ℕ → ℕ} {c : ℝ}
    (hzd : PlltScoreDigits β z a c) (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) (C₀ : ℝ) :
    ∃ CR X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree →
      ∀ n ∈ Icc 1 ⌊X⌋₊, |(z (intEval P n + b) : ℝ) -
        plltInnerSum β P.natDegree X a (intEval P n + b)| ≤ CR * innerW β P.natDegree X := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨Bt, K, hBt, hK, hneg, hmodel⟩ := pllt_digit_model β hP hzd
  set s := P.natDegree with hsdef
  set CP : ℝ := ∑ i ∈ range (s + 1), |(P.coeff i : ℝ)| with hCP
  have hCP0 : 0 ≤ CP := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set C' : ℝ := CP + |C₀| + 1 with hC'
  obtain ⟨c₁, hc₁⟩ := pow_unbounded_of_one_lt (K * C') hβ
  obtain ⟨L₁, hL₁3, hlarge⟩ := pllt_large 0 0 1 0 1 1 1 0 one_pos one_pos one_pos one_pos
  set K0 : ℝ := |((z 0 : ℤ) : ℝ)| with hK0
  refine ⟨K0 + Bt + (2 + c₁) * ⌊β⌋₊, max 2 (β ^ L₁), fun X hX b hb n hn => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 < X := by linarith
  have hLL := plawL_ge hβ hdeg L₁ hX
  obtain ⟨-, ht1, -, -, hwh, -, -, -, -, -, htw⟩ := hlarge _ hLL
  simp only [plltInnerSum, innerW, innerLen, innerT]
  set L := plawL β s X with hLdef
  set t := Real.log L with htdef
  set h : ℕ := ⌈L⌉₊ with hhdef
  set w : ℕ := ⌈t ^ 9⌉₊ with hwdef
  have hw1 : (1 : ℝ) ≤ w := le_trans ht1 htw
  have hw2 : 2 * w ≤ h := by omega
  set v : ℤ := intEval P n + b with hvdef
  set v' : ℕ := v.toNat with hv'def
  -- the size of the input
  have hn1 := Finset.mem_Icc.1 hn
  have hnX : (n : ℝ) ≤ X := (Nat.cast_le.2 hn1.2).trans (Nat.floor_le hX0.le)
  have hXs : 1 ≤ X ^ s := one_le_pow₀ (by linarith)
  have hv'le : (v' : ℝ) + 1 ≤ C' * β ^ h := by
    have h1 : (intEval P n : ℝ) ≤ CP * X ^ s := intEval_le_bound P (by linarith) hnX
    have h2 : (b : ℝ) ≤ |C₀| * X ^ s :=
      hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have h3 : (v' : ℝ) = max (v : ℝ) 0 := by
      have : ((v.toNat : ℤ) : ℝ) = ((max v 0 : ℤ) : ℝ) := by rw [Int.toNat_eq_max]
      rw [hv'def]; push_cast at this ⊢; exact this
    have h4 : (v' : ℝ) ≤ (CP + |C₀|) * X ^ s := by
      rw [h3]
      refine max_le ?_ (by positivity)
      rw [hvdef]; push_cast; nlinarith
    have h5 : X ^ s ≤ β ^ h := by
      rw [← rpow_plawL hβ hX0 s, ← hLdef, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hβ.le (Nat.le_ceil L)
    have h6 : (v' : ℝ) + 1 ≤ C' * X ^ s := by rw [hC']; nlinarith
    exact h6.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  -- the digits vanish above `h + c₁`
  obtain ⟨hdig, hpow, T, hT, hzT⟩ := hmodel v'
  have hvan : ∀ i, h + c₁ ≤ i → a v' i = 0 := by
    intro i hi
    by_contra hne
    have h1 := hpow i (Nat.one_le_iff_ne_zero.2 hne)
    have h2 : K * ((v' : ℝ) + 1) ≤ K * C' * β ^ h := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv'le hK
    have h3 : K * C' * β ^ h < β ^ c₁ * β ^ h :=
      mul_lt_mul_of_pos_right hc₁ (pow_pos hβ0 h)
    have h4 : β ^ c₁ * β ^ h ≤ β ^ i := by
      rw [← pow_add]; exact pow_le_pow_right₀ hβ.le (by omega)
    linarith
  have hzv' := hzT (h + c₁) hvan
  have hdiff := inner_diff_le (fun i => (a v' i : ℝ)) hw2 (fun i => Nat.cast_nonneg _)
    (B := (⌊β⌋₊ : ℝ)) (fun i => by exact_mod_cast hdig i) (fun i hi => by simp [hvan i hi]) (le_refl (h + c₁))
  -- the input `v` against `v'`
  have hvv : |((z v : ℤ) : ℝ) - ((z v' : ℤ) : ℝ)| ≤ K0 := by
    rcases le_or_gt 0 v with hv0 | hv0
    · have : ((v' : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
      rw [this, sub_self, abs_zero]; exact abs_nonneg _
    · have h1 : v' = 0 := Int.toNat_eq_zero.2 hv0.le
      rw [hneg v hv0, h1]; simp [hK0]
  have hfl : (0 : ℝ) ≤ ⌊β⌋₊ := Nat.cast_nonneg _
  calc |((z v : ℤ) : ℝ) - ∑ i ∈ Ico w (h - w), (a v' i : ℝ)|
      ≤ |((z v : ℤ) : ℝ) - ((z v' : ℤ) : ℝ)| + |T| +
          |∑ i ∈ range (h + c₁), (a v' i : ℝ) - ∑ i ∈ Ico w (h - w), (a v' i : ℝ)| := by
        have h1 := abs_sub_le ((z v : ℤ) : ℝ) ((z v' : ℤ) : ℝ)
          (∑ i ∈ Ico w (h - w), (a v' i : ℝ))
        have h2 : |((z v' : ℤ) : ℝ) - ∑ i ∈ Ico w (h - w), (a v' i : ℝ)| ≤
            |T| + |∑ i ∈ range (h + c₁), (a v' i : ℝ) - ∑ i ∈ Ico w (h - w), (a v' i : ℝ)| := by
          rw [hzv', add_sub_assoc]; exact abs_add_le _ _
        linarith
    _ ≤ K0 + Bt + (2 * w + c₁) * ⌊β⌋₊ := by linarith
    _ ≤ (K0 + Bt + (2 + c₁) * ⌊β⌋₊) * w := by
        have hK00 : 0 ≤ K0 := abs_nonneg _
        have e1 : K0 * 1 ≤ K0 * w := mul_le_mul_of_nonneg_left hw1 hK00
        have e2 : Bt * 1 ≤ Bt * w := mul_le_mul_of_nonneg_left hw1 hBt
        have e3 : ((c₁ : ℝ) * ⌊β⌋₊) * 1 ≤ ((c₁ : ℝ) * ⌊β⌋₊) * w :=
          mul_le_mul_of_nonneg_left hw1 (by positivity)
        linarith

end GelfondSarnak.LocalLaws
