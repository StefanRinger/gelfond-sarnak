import GelfondSarnak.LocalLaws.BergmanCmpHaar

/-!
# The stationary binary chain against the Haar cells

Paper, `pisot-laws.tex`, Section `cllt:bgmodel`, "Projection of the chain" (the digit process
of the pair chain is the stationary binary chain `P₀₀ = 1/φ`, `P₀₁ = 1/φ²`, `P₁₀ = 1`, with a
uniform sheet), and the proof of Lemma `cllt:bgcompare`:

* `bgcLen n`: the lists of length `n`; `bgcBE n x F`: the expectation of `F` over the next `n`
  digits of the binary chain after the digit `x`;
* `bgcPB w = ∑_x Pr_bin(x, w)`: the stationary probability of the word `w` (top digit first);
* `bgcb_area_pb`: the Haar area of the cell of a legal word on `[lo, lo + n)` differs from
  `bgcPB` of its digit list by at most `φ^{−2(lo−1)} bgcPB`;
* `bgcb_haar_chain`: hence the two weightings of any bounded function of the digits and the
  sheet differ by at most `φ^{−2(lo−1)}`;
* `bgcb_marker`: "disjoint blocks of five digits, each `01000` with conditional probability at
  least `φ^{−5}`": the probability of no marker in `K` blocks is at most `(1 − φ^{−5})^K`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ## Lists of a given length -/

/-- The finite set of lists of length `n`. -/
def bgcLen {α : Type} [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => Finset.univ.biUnion fun a => (bgcLen n).image (List.cons a)

theorem mem_bgcLen {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} {l : List α} :
    l ∈ bgcLen n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [bgcLen, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [bgcLen, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, l', hl', rfl⟩; simp [hl']
    · intro hl
      cases l with
      | nil => simp at hl
      | cons a l' => exact ⟨a, l', by simpa using hl, rfl⟩

theorem bgcLen_sum_succ {α : Type} [Fintype α] [DecidableEq α] {M : Type} [AddCommMonoid M]
    (n : ℕ) (F : List α → M) :
    ∑ l ∈ bgcLen (n + 1), F l = ∑ a : α, ∑ l ∈ bgcLen n, F (a :: l) := by
  simp only [bgcLen]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image]
    intro x _ y _ h
    exact List.cons_injective h
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨l1, -, rfl⟩ := h1
    obtain ⟨l2, -, h⟩ := h2
    exact hab (List.cons_eq_cons.mp h).1.symm

theorem bgcLen_sum_zero {α : Type} [Fintype α] [DecidableEq α] {M : Type} [AddCommMonoid M]
    (F : List α → M) : ∑ l ∈ bgcLen 0, F l = F [] := by
  simp [bgcLen]

/-! ## The binary chain -/

/-- `𝔼_x F(w)` over the next `n` digits `w` of the descending binary chain after the digit
`x`. -/
def bgcBE : ℕ → Bool → (List Bool → ℝ) → ℝ
  | 0, _, F => F []
  | n + 1, x, F => bgBinTrans x false * bgcBE n false (fun l => F (false :: l)) +
      bgBinTrans x true * bgcBE n true (fun l => F (true :: l))

theorem bgcb_trans_nonneg (x y : Bool) : 0 ≤ bgBinTrans x y := by
  have := Real.goldenRatio_pos
  cases x <;> cases y <;> simp [bgBinTrans] <;> positivity

theorem bgcb_trans_sum (x : Bool) : bgBinTrans x false + bgBinTrans x true = 1 := by
  have hφ := Real.goldenRatio_pos
  have hsq := Real.goldenRatio_sq
  cases x
  · simp only [bgBinTrans]
    have h2 : φ ^ 2 ≠ 0 := by positivity
    rw [div_add_div _ _ hφ.ne' h2, div_eq_one_iff_eq (mul_ne_zero hφ.ne' h2)]
    linear_combination (-φ) * hsq
  · simp [bgBinTrans]

theorem bgcBE_congr {n : ℕ} {x : Bool} {F G : List Bool → ℝ}
    (h : ∀ l : List Bool, l.length = n → F l = G l) : bgcBE n x F = bgcBE n x G := by
  induction n generalizing x F G with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [bgcBE]
    rw [ih (fun l hl => h (false :: l) (by simp [hl])), ih (fun l hl => h (true :: l) (by simp [hl]))]

theorem bgcBE_mono {n : ℕ} {x : Bool} {F G : List Bool → ℝ}
    (h : ∀ l : List Bool, l.length = n → F l ≤ G l) : bgcBE n x F ≤ bgcBE n x G := by
  induction n generalizing x F G with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [bgcBE]
    have h1 := ih (x := false) (fun l hl => h (false :: l) (by simp [hl]))
    have h2 := ih (x := true) (fun l hl => h (true :: l) (by simp [hl]))
    have := bgcb_trans_nonneg x false
    have := bgcb_trans_nonneg x true
    gcongr

theorem bgcBE_const (n : ℕ) (x : Bool) (c : ℝ) : bgcBE n x (fun _ => c) = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [bgcBE, ih]
    rw [← add_mul, bgcb_trans_sum, one_mul]

theorem bgcBE_add (n : ℕ) (x : Bool) (F G : List Bool → ℝ) :
    bgcBE n x (fun l => F l + G l) = bgcBE n x F + bgcBE n x G := by
  induction n generalizing x F G with
  | zero => rfl
  | succ n ih =>
    simp only [bgcBE]
    rw [ih, ih]; ring

theorem bgcBE_smul (n : ℕ) (x : Bool) (c : ℝ) (F : List Bool → ℝ) :
    bgcBE n x (fun l => c * F l) = c * bgcBE n x F := by
  induction n generalizing x F with
  | zero => rfl
  | succ n ih =>
    simp only [bgcBE]
    rw [ih, ih]; ring

theorem bgcBE_nonneg {n : ℕ} {x : Bool} {F : List Bool → ℝ}
    (h : ∀ l : List Bool, l.length = n → 0 ≤ F l) : 0 ≤ bgcBE n x F := by
  have := bgcBE_mono (x := x) (F := fun _ => (0 : ℝ)) (G := F) h
  rwa [bgcBE_const] at this

/-- The last digit of `x :: l`. -/
def bgcLastB : Bool → List Bool → Bool
  | x, [] => x
  | _, y :: l => bgcLastB y l

theorem bgcBE_split (a b : ℕ) (x : Bool) (F : List Bool → ℝ) :
    bgcBE (a + b) x F = bgcBE a x (fun l1 => bgcBE b (bgcLastB x l1) (fun l2 => F (l1 ++ l2))) := by
  induction a generalizing x F with
  | zero => simp [bgcBE, bgcLastB]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [bgcBE]
    rw [ih, ih]
    rfl

/-- The chain weight `∏ P(w_k, w_{k+1})` along `x :: w`. -/
def bgcCW (x : Bool) (w : List Bool) : ℝ :=
  ((List.zip (x :: w) w).map fun yz => bgBinTrans yz.1 yz.2).prod

theorem bgcCW_nil (x : Bool) : bgcCW x [] = 1 := rfl

theorem bgcCW_cons (x y : Bool) (w : List Bool) : bgcCW x (y :: w) = bgBinTrans x y * bgcCW y w := by
  simp [bgcCW]

theorem bgcb_binProb (x : Bool) (w : List Bool) : bgBinProb x w = bgBinStat x * bgcCW x w := rfl

theorem bgcb_sum_cw (n : ℕ) (x : Bool) (F : List Bool → ℝ) :
    ∑ w ∈ bgcLen n, bgcCW x w * F w = bgcBE n x F := by
  induction n generalizing x F with
  | zero => simp [bgcLen_sum_zero, bgcCW_nil, bgcBE]
  | succ n ih =>
    rw [bgcLen_sum_succ, Fintype.sum_bool]
    simp only [bgcCW_cons, mul_assoc, ← Finset.mul_sum]
    rw [ih, ih]
    simp only [bgcBE]
    ring

/-- The stationary probability `∑_x Pr_bin(x, w)` of the digit word `w` (top digit first). -/
def bgcPB (w : List Bool) : ℝ := bgBinProb false w + bgBinProb true w

theorem bgcb_stat_nonneg (x : Bool) : 0 ≤ bgBinStat x := by
  have := Real.goldenRatio_pos
  cases x <;> simp [bgBinStat] <;> positivity

theorem bgcb_cw_nonneg (x : Bool) (w : List Bool) : 0 ≤ bgcCW x w := by
  induction w generalizing x with
  | nil => simp [bgcCW_nil]
  | cons y w ih => rw [bgcCW_cons]; exact mul_nonneg (bgcb_trans_nonneg _ _) (ih _)

theorem bgcPB_nonneg (w : List Bool) : 0 ≤ bgcPB w := by
  unfold bgcPB
  rw [bgcb_binProb, bgcb_binProb]
  exact add_nonneg (mul_nonneg (bgcb_stat_nonneg _) (bgcb_cw_nonneg _ _))
    (mul_nonneg (bgcb_stat_nonneg _) (bgcb_cw_nonneg _ _))

theorem bgcb_sum_pb (n : ℕ) (F : List Bool → ℝ) :
    ∑ w ∈ bgcLen n, bgcPB w * F w =
      bgBinStat false * bgcBE n false F + bgBinStat true * bgcBE n true F := by
  simp only [bgcPB, bgcb_binProb, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    bgcb_sum_cw]

theorem bgcb_stat_sum : bgBinStat false + bgBinStat true = 1 := by
  have := Real.goldenRatio_pos
  simp only [bgBinStat]
  simp
  field_simp
  ring

theorem bgcb_sum_pb_one (n : ℕ) : ∑ w ∈ bgcLen n, bgcPB w = 1 := by
  have := bgcb_sum_pb n (fun _ => 1)
  simp only [mul_one, bgcBE_const] at this
  rw [this, bgcb_stat_sum]

/-! ## Legal digit lists and words -/

theorem bgcb_legalB_iff (l : List Bool) : bgLegalB l = true ↔
    ∀ p, p + 1 < l.length → ¬(l.getD p false = true ∧ l.getD (p + 1) false = true) := by
  induction l with
  | nil => simp [bgLegalB]
  | cons a l ih =>
    cases l with
    | nil => simp [bgLegalB]
    | cons b w =>
      simp only [bgLegalB, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at ih ⊢
      rw [ih]
      constructor
      · rintro ⟨hab, hrest⟩ p hp
        cases p with
        | zero => simp only [List.getD_cons_zero, List.getD_cons_succ]; cases a <;> cases b <;> simp_all
        | succ p =>
          simp only [List.getD_cons_succ]
          exact hrest p (by simp at hp ⊢; omega)
      · intro h
        refine ⟨?_, fun p hp => ?_⟩
        · have := h 0 (by simp)
          simp only [List.getD_cons_zero, List.getD_cons_succ] at this
          cases a <;> cases b <;> simp_all
        · have := h (p + 1) (by simp at hp ⊢; omega)
          simpa only [List.getD_cons_succ] using this

/-- The digit list (top digit first) of a word on `[a, h)`. -/
def bgcBits (W : ℕ → ℕ) (a h : ℕ) : List Bool :=
  (List.range (h - a)).map fun p => decide (W (h - 1 - p) = 1)

/-- The word on `[a, h)` of a digit list (top digit first). -/
def bgcWordL (ws : List Bool) (a h : ℕ) : ℕ → ℕ :=
  fun i => if a ≤ i ∧ i < h then (if ws.getD (h - 1 - i) false then 1 else 0) else 0

theorem bgcBits_length (W : ℕ → ℕ) (a h : ℕ) : (bgcBits W a h).length = h - a := by
  simp [bgcBits]

theorem bgcBits_getD (W : ℕ → ℕ) (a h : ℕ) {p : ℕ} (hp : p < h - a) :
    (bgcBits W a h).getD p false = decide (W (h - 1 - p) = 1) := by
  rw [List.getD_eq_getElem _ _ (by rw [bgcBits_length]; exact hp)]
  simp [bgcBits]

theorem bgcBits_legal {W : ℕ → ℕ} {a h : ℕ} (hW : FibLegalOn W a h) :
    bgLegalB (bgcBits W a h) = true := by
  rw [bgcb_legalB_iff]
  intro p hp
  rw [bgcBits_length] at hp
  rw [bgcBits_getD W a h (by omega), bgcBits_getD W a h hp]
  simp only [decide_eq_true_eq]
  intro ⟨h1, h2⟩
  have := hW.2.1 (h - 1 - (p + 1))
  rw [show h - 1 - (p + 1) + 1 = h - 1 - p from by omega] at this
  exact this ⟨h2, h1⟩

theorem bgcWordL_bits {W : ℕ → ℕ} {a h : ℕ} (hW : FibLegalOn W a h) :
    bgcWordL (bgcBits W a h) a h = W := by
  funext i
  unfold bgcWordL
  split_ifs with hi hb
  · rw [bgcBits_getD W a h (by omega), show h - 1 - (h - 1 - i) = i from by omega] at hb
    simp only [decide_eq_true_eq] at hb
    exact hb.symm
  · rw [bgcBits_getD W a h (by omega), show h - 1 - (h - 1 - i) = i from by omega] at hb
    simp only [decide_eq_true_eq] at hb
    have := hW.1 i
    omega
  · exact (hW.2.2 i (by omega)).symm

theorem bgcWordL_legal {ws : List Bool} {a h : ℕ} (hl : bgLegalB ws = true) :
    FibLegalOn (bgcWordL ws a h) a h := by
  rw [bgcb_legalB_iff] at hl
  refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · unfold bgcWordL; split_ifs <;> omega
  · intro ⟨h1, h2⟩
    unfold bgcWordL at h1 h2
    by_cases c1 : a ≤ i ∧ i < h
    · by_cases c3 : a ≤ i + 1 ∧ i + 1 < h
      · rw [if_pos c1] at h1
        rw [if_pos c3] at h2
        by_cases c2 : ws.getD (h - 1 - i) false = true
        · by_cases c4 : ws.getD (h - 1 - (i + 1)) false = true
          · by_cases hlen : h - 1 - i < ws.length
            · apply hl (h - 1 - (i + 1)) (by omega)
              rw [show h - 1 - (i + 1) + 1 = h - 1 - i from by omega]
              exact ⟨c4, c2⟩
            · rw [List.getD_eq_default _ _ (by omega)] at c2; simp at c2
          · rw [if_neg c4] at h2; omega
        · rw [if_neg c2] at h1; omega
      · rw [if_neg c3] at h2; omega
    · rw [if_neg c1] at h1; omega
  · unfold bgcWordL; rw [if_neg (by omega)]

theorem bgcBits_wordL {ws : List Bool} {a h : ℕ} (hlen : ws.length = h - a) :
    bgcBits (bgcWordL ws a h) a h = ws := by
  apply List.ext_getElem
  · rw [bgcBits_length, hlen]
  · intro p h1 h2
    rw [← List.getD_eq_getElem _ false h1, ← List.getD_eq_getElem _ false h2]
    rw [bgcBits_length] at h1
    rw [bgcBits_getD _ a h h1]
    unfold bgcWordL
    rw [if_pos ⟨by omega, by omega⟩, show h - 1 - (h - 1 - p) = p from by omega]
    cases ws.getD p false <;> simp

/-- The reindexing of the legal words on `[a, h)` by their digit lists. -/
theorem bgcb_sum_words {M : Type} [AddCommMonoid M] {a h : ℕ} (ha : 2 ≤ a) (hah : a < h)
    (f : List Bool → M) :
    ∑ W ∈ bgcWords a h, f (bgcBits W a h) =
      ∑ ws ∈ (bgcLen (h - a)).filter (fun ws => bgLegalB ws = true), f ws := by
  refine Finset.sum_nbij' (fun W => bgcBits W a h) (fun ws => bgcWordL ws a h) ?_ ?_ ?_ ?_ ?_
  · intro W hW
    rw [mem_bgcWords ha hah] at hW
    simp only [Finset.mem_filter, mem_bgcLen]
    exact ⟨bgcBits_length W a h, bgcBits_legal hW⟩
  · intro ws hws
    simp only [Finset.mem_filter, mem_bgcLen] at hws
    rw [mem_bgcWords ha hah]
    exact bgcWordL_legal hws.2
  · intro W hW
    rw [mem_bgcWords ha hah] at hW
    exact bgcWordL_bits hW
  · intro ws hws
    simp only [Finset.mem_filter, mem_bgcLen] at hws
    exact bgcBits_wordL hws.1
  · intro W _; rfl

/-! ## The stationary probability of a word and the Haar area -/

/-- `u(0) = φ`, `u(1) = 1`. -/
def bgcU (b : Bool) : ℝ := if b then 1 else φ

theorem bgcb_cw_illegal {w : List Bool} (hw : bgLegalB w = false) (x : Bool) : bgcCW x w = 0 := by
  induction w generalizing x with
  | nil => simp [bgLegalB] at hw
  | cons a w ih =>
    cases w with
    | nil => simp [bgLegalB] at hw
    | cons b r =>
      simp only [bgLegalB, Bool.and_eq_false_iff, Bool.not_eq_false'] at hw
      rw [bgcCW_cons]
      rcases hw with hab | hrest
      · rw [bgcCW_cons]
        simp only [Bool.and_eq_true] at hab
        rw [hab.1, hab.2]; simp [bgBinTrans]
      · rw [ih hrest a, mul_zero]

theorem bgcb_pb_illegal {w : List Bool} (hw : bgLegalB w = false) : bgcPB w = 0 := by
  unfold bgcPB
  rw [bgcb_binProb, bgcb_binProb, bgcb_cw_illegal hw, bgcb_cw_illegal hw]
  ring

theorem bgcb_sqrt5 : φ * √5 = 1 + φ ^ 2 := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have : φ = (1 + √5) / 2 := rfl
  rw [this]; nlinarith

theorem bgcb_cw_closed (t : Bool) (rest : List Bool) (hl : bgLegalB (t :: rest) = true) :
    bgcCW t rest * φ ^ rest.length * bgcU t = bgcU (bgcLastB t rest) := by
  induction rest generalizing t with
  | nil => simp [bgcCW_nil, bgcLastB]
  | cons t' r ih =>
    simp only [bgLegalB, Bool.and_eq_true, Bool.not_eq_true'] at hl
    obtain ⟨hab, hrest⟩ := hl
    have ih' := ih t' hrest
    simp only [bgcLastB]
    rw [← ih', bgcCW_cons, List.length_cons, pow_succ]
    have hφ := Real.goldenRatio_pos
    have hsq := Real.goldenRatio_sq
    have key : bgBinTrans t t' * φ * bgcU t = bgcU t' := by
      cases t <;> cases t' <;> simp only [bgBinTrans, bgcU, Bool.false_eq_true, ↓reduceIte]
      · rw [one_div, inv_mul_cancel₀ hφ.ne', one_mul]
      · rw [one_div, mul_assoc, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hφ.ne')]
      · ring
      · simp at hab
    calc bgBinTrans t t' * bgcCW t' r * (φ ^ r.length * φ) * bgcU t =
        (bgBinTrans t t' * φ * bgcU t) * (bgcCW t' r * φ ^ r.length) := by ring
      _ = bgcCW t' r * φ ^ r.length * bgcU t' := by rw [key]; ring

theorem bgcb_pb_closed (t : Bool) (rest : List Bool) (hl : bgLegalB (t :: rest) = true) :
    bgcPB (t :: rest) * φ ^ (rest.length + 1) * √5 = bgcU t * bgcU (bgcLastB t rest) := by
  have hstat : bgBinStat false * bgBinTrans false t + bgBinStat true * bgBinTrans true t =
      bgBinStat t := by
    have hφ := Real.goldenRatio_pos
    have hsq := Real.goldenRatio_sq
    have g0 : ∀ q : ℝ, 0 < q → q ^ 2 = q + 1 →
        q ^ 2 / (1 + q ^ 2) * (1 / q) + 1 / (1 + q ^ 2) * 1 = q ^ 2 / (1 + q ^ 2) := by
      intro q hq hs
      have : 0 < 1 + q ^ 2 := by positivity
      field_simp
      linarith
    have g1 : ∀ q : ℝ, 0 < q → q ^ 2 = q + 1 →
        q ^ 2 / (1 + q ^ 2) * (1 / q ^ 2) + 1 / (1 + q ^ 2) * 0 = 1 / (1 + q ^ 2) := by
      intro q hq hs
      have : 0 < 1 + q ^ 2 := by positivity
      field_simp
      ring
    cases t <;> simp only [bgBinStat, bgBinTrans, Bool.false_eq_true, ↓reduceIte]
    · exact g0 φ hφ hsq
    · exact g1 φ hφ hsq
  have hpb : bgcPB (t :: rest) = bgBinStat t * bgcCW t rest := by
    unfold bgcPB
    rw [bgcb_binProb, bgcb_binProb, bgcCW_cons, bgcCW_cons, ← hstat]; ring
  have hsu : bgBinStat t * φ * √5 = bgcU t * bgcU t := by
    have hφ := Real.goldenRatio_pos
    have h5 := bgcb_sqrt5
    have hpos : 0 < 1 + φ ^ 2 := by positivity
    have g : ∀ q c : ℝ, 0 < c → c / c = 1 := fun q c hc => div_self hc.ne'
    cases t <;> simp only [bgBinStat, bgcU, Bool.false_eq_true, ↓reduceIte]
    · rw [mul_assoc, h5, div_mul_cancel₀ _ hpos.ne']; ring
    · rw [mul_assoc, h5, div_mul_cancel₀ _ hpos.ne']; ring
  rw [hpb, ← bgcb_cw_closed t rest hl, pow_succ]
  calc bgBinStat t * bgcCW t rest * (φ ^ rest.length * φ) * √5 =
      (bgBinStat t * φ * √5) * (bgcCW t rest * φ ^ rest.length) := by ring
    _ = bgcU t * (bgcCW t rest * φ ^ rest.length * bgcU t) := by rw [hsu]; ring

theorem bgcb_binet (m : ℕ) : |√5 * Nat.fib m - φ ^ m| = (φ ^ m)⁻¹ := by
  have h5 : √5 ≠ 0 := by positivity
  rw [Real.coe_fib_eq, mul_div_cancel₀ _ h5]
  rw [show φ ^ m - ψ ^ m - φ ^ m = -(ψ ^ m) by ring, abs_neg, abs_pow]
  have : |ψ| = φ⁻¹ := by
    rw [Real.inv_goldenRatio, abs_of_neg Real.goldenConj_neg]
  rw [this, inv_pow]

theorem bgcb_area_eq {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) {W : ℕ → ℕ} (hW : FibLegalOn W a h) :
    bgcArea W a h = Nat.fib (a - W a) * (φ * bgcU (decide (W (h - 1) = 1))) * (φ ^ h)⁻¹ := by
  have hv := ((fibCellsStatement_holds.2.2.2.1 a h ha hah).1 W hW).2
  unfold bgcArea
  rw [hv]
  have hφ := Real.goldenRatio_pos
  have hB : 1 - fibPolyB W h = φ * bgcU (decide (W (h - 1) = 1)) := by
    unfold fibPolyB bgcU
    have hinv := bgch_inv_phi
    have hsq := Real.goldenRatio_sq
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hW.1 (h - 1)) with h0 | h1
    · rw [h0]
      simp only [↓reduceIte, decide_eq_true_eq, zero_ne_one, decide_false, Bool.false_eq_true]
      linear_combination (-1 : ℝ) * hsq
    · rw [h1]
      simp only [one_ne_zero, ↓reduceIte, decide_true]
      rw [hinv]; ring
  rw [ENNReal.toReal_ofReal]
  · unfold fibPolyR; rw [hB, zpow_neg, zpow_natCast]
  · unfold fibPolyR; rw [hB]
    have : 0 < bgcU (decide (W (h - 1) = 1)) := by unfold bgcU; split_ifs <;> positivity
    positivity

/-- Paper: `cllt:bgcompare`, proof: the Haar area of the cell of a legal word on `[a, h)` and
the stationary binary probability of its digits differ by the factor `1 − (ψ/φ)^{a − w_a}`. -/
theorem bgcb_area_pb {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) {W : ℕ → ℕ} (hW : FibLegalOn W a h) :
    |bgcArea W a h - bgcPB (bgcBits W a h)| ≤ (φ ^ 2)⁻¹ ^ (a - 1) * bgcPB (bgcBits W a h) := by
  have hφ := Real.goldenRatio_pos
  have hφ1 := Real.one_lt_goldenRatio
  set n := h - a with hn
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set t := decide (W (h - 1) = 1)
  set bot := decide (W a = 1)
  set rest := (List.range k).map fun p => decide (W (h - 1 - (p + 1)) = 1) with hrest
  have hbits : bgcBits W a h = t :: rest := by
    unfold bgcBits; rw [← hn, hk, List.range_succ_eq_map]
    simp [t, rest, Function.comp_def]
  have hlast : bgcLastB t rest = bot := by
    have h1 : ∀ (x : Bool) (l : List Bool), bgcLastB x l = (x :: l).getD l.length false := by
      intro x l
      induction l generalizing x with
      | nil => rfl
      | cons y l ih => simp only [bgcLastB, ih, List.length_cons, List.getD_cons_succ]
    rw [h1, ← hbits, show rest.length = k by simp [rest]]
    rw [bgcBits_getD W a h (by omega), show h - 1 - k = a from by omega]
  have hl := bgcBits_legal hW
  rw [hbits] at hl ⊢
  have hpb := bgcb_pb_closed t rest hl
  rw [hlast, show rest.length = k by simp [rest]] at hpb
  rw [bgcb_area_eq ha hah hW]
  change |(Nat.fib (a - W a) : ℝ) * (φ * bgcU t) * (φ ^ h)⁻¹ - _| ≤ _
  have h5 : 0 < √5 := by positivity
  have hpbv : bgcPB (t :: rest) = bgcU t * bgcU bot / (φ ^ (k + 1) * √5) := by
    rw [eq_div_iff (by positivity)]; rw [← hpb]; ring
  have hut : 0 < bgcU t := by unfold bgcU; split_ifs <;> positivity
  have hh : φ ^ h = φ ^ a * φ ^ (k + 1) := by rw [show h = a + (k + 1) by omega, pow_add]
  rw [hpbv, hh]
  have hφa : 0 < φ ^ a := by positivity
  have hφk : 0 < φ ^ (k + 1) := by positivity
  -- the difference is `c · D` with `c = u(t)/(φ^{k+1}√5)`
  have hc : 0 < bgcU t / (φ ^ (k + 1) * √5) := by positivity
  have hdiff : (Nat.fib (a - W a) : ℝ) * (φ * bgcU t) * (φ ^ a * φ ^ (k + 1))⁻¹ -
      bgcU t * bgcU bot / (φ ^ (k + 1) * √5) =
      bgcU t / (φ ^ (k + 1) * √5) * (φ * (√5 * Nat.fib (a - W a)) / φ ^ a - bgcU bot) := by
    field_simp
  rw [hdiff, abs_mul, abs_of_pos hc]
  rw [show (φ ^ 2)⁻¹ ^ (a - 1) * (bgcU t * bgcU bot / (φ ^ (k + 1) * √5)) =
    bgcU t / (φ ^ (k + 1) * √5) * ((φ ^ 2)⁻¹ ^ (a - 1) * bgcU bot) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hW.1 a) with h0 | h1
  · have hb : bot = false := by simp [bot, h0]
    rw [hb, h0, Nat.sub_zero]
    simp only [bgcU, Bool.false_eq_true, ↓reduceIte]
    have := bgcb_binet a
    rw [show φ * (√5 * Nat.fib a) / φ ^ a - φ = φ * (√5 * Nat.fib a - φ ^ a) / φ ^ a by
      field_simp, abs_div, abs_mul, abs_of_pos hφ, this, abs_of_pos hφa]
    rw [show φ * (φ ^ a)⁻¹ / φ ^ a = φ * ((φ ^ 2)⁻¹ ^ a) by
      rw [inv_pow, ← pow_mul, mul_comm 2 a, pow_mul]; field_simp]
    rw [mul_comm ((φ ^ 2)⁻¹ ^ (a - 1)) φ]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) ?_ (by omega)) hφ.le
    exact inv_le_one_of_one_le₀ (by nlinarith)
  · have hb : bot = true := by simp [bot, h1]
    rw [hb, h1]
    simp only [bgcU, ↓reduceIte, mul_one]
    have := bgcb_binet (a - 1)
    have hpa : φ ^ a = φ * φ ^ (a - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpa1 : 0 < φ ^ (a - 1) := by positivity
    rw [hpa, show φ * (√5 * Nat.fib (a - 1)) / (φ * φ ^ (a - 1)) - 1 =
      (√5 * Nat.fib (a - 1) - φ ^ (a - 1)) / φ ^ (a - 1) by field_simp, abs_div, this,
      abs_of_pos hpa1]
    rw [inv_pow, ← pow_mul, mul_comm 2 (a - 1), pow_mul]
    rw [div_eq_mul_inv, ← mul_inv, ← sq]

/-- Paper: `cllt:bgcompare`, proof, the Haar/model comparison: for a bounded function `Ψ` of
the digits and the sheet, its mean under the Haar cells (`area/5` for each word and sheet) and
under the stationary chain (`Pr_bin/5`) differ by at most `φ^{−2(a−1)}`. -/
theorem bgcb_haar_chain {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (Ψ : List Bool → ZMod 5 → ℂ)
    (hΨ : ∀ w σ, ‖Ψ w σ‖ ≤ 1) :
    ‖(∑ W ∈ bgcWords a h, ∑ σ : ZMod 5, ((bgcArea W a h / 5 : ℝ) : ℂ) * Ψ (bgcBits W a h) σ) -
        ∑ w ∈ bgcLen (h - a), ∑ σ : ZMod 5, ((bgcPB w / 5 : ℝ) : ℂ) * Ψ w σ‖ ≤
      (φ ^ 2)⁻¹ ^ (a - 1) := by
  set ε := (φ ^ 2)⁻¹ ^ (a - 1)
  have hε : 0 ≤ ε := by positivity
  set areaL : List Bool → ℝ := fun w => bgcArea (bgcWordL w a h) a h
  have h1 : ∑ W ∈ bgcWords a h, ∑ σ : ZMod 5, ((bgcArea W a h / 5 : ℝ) : ℂ) * Ψ (bgcBits W a h) σ =
      ∑ w ∈ (bgcLen (h - a)).filter (fun ws => bgLegalB ws = true),
        ∑ σ : ZMod 5, ((areaL w / 5 : ℝ) : ℂ) * Ψ w σ := by
    rw [← bgcb_sum_words ha hah (fun w => ∑ σ : ZMod 5, ((areaL w / 5 : ℝ) : ℂ) * Ψ w σ)]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [mem_bgcWords ha hah] at hW
    simp only [areaL, bgcWordL_bits hW]
  have h2 : ∑ w ∈ bgcLen (h - a), ∑ σ : ZMod 5, ((bgcPB w / 5 : ℝ) : ℂ) * Ψ w σ =
      ∑ w ∈ (bgcLen (h - a)).filter (fun ws => bgLegalB ws = true),
        ∑ σ : ZMod 5, ((bgcPB w / 5 : ℝ) : ℂ) * Ψ w σ := by
    rw [← Finset.sum_filter_add_sum_filter_not (bgcLen (h - a)) (fun ws => bgLegalB ws = true)]
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun w hw => ?_
    simp only [Finset.mem_filter, Bool.not_eq_true] at hw
    simp [bgcb_pb_illegal hw.2]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hterm : ∀ w ∈ (bgcLen (h - a)).filter (fun ws => bgLegalB ws = true),
      ‖(∑ σ : ZMod 5, ((areaL w / 5 : ℝ) : ℂ) * Ψ w σ) -
          ∑ σ : ZMod 5, ((bgcPB w / 5 : ℝ) : ℂ) * Ψ w σ‖ ≤ ε * bgcPB w := by
    intro w hw
    simp only [Finset.mem_filter, mem_bgcLen] at hw
    have hWl := bgcWordL_legal (a := a) (h := h) hw.2
    have hab := bgcb_area_pb ha hah hWl
    rw [bgcBits_wordL hw.1] at hab
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hσ : ∀ σ : ZMod 5, ‖((areaL w / 5 : ℝ) : ℂ) * Ψ w σ - ((bgcPB w / 5 : ℝ) : ℂ) * Ψ w σ‖ ≤
        ε * bgcPB w / 5 := by
      intro σ
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have : |areaL w / 5 - bgcPB w / 5| ≤ ε * bgcPB w / 5 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
        exact div_le_div_of_nonneg_right hab (by norm_num)
      calc |areaL w / 5 - bgcPB w / 5| * ‖Ψ w σ‖ ≤ (ε * bgcPB w / 5) * 1 :=
            mul_le_mul this (hΨ w σ) (norm_nonneg _)
              (div_nonneg (mul_nonneg hε (bgcPB_nonneg w)) (by norm_num))
        _ = ε * bgcPB w / 5 := by ring
    refine (Finset.sum_le_sum fun σ _ => hσ σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have := bgcPB_nonneg w
    linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  calc ε * ∑ w ∈ (bgcLen (h - a)).filter (fun ws => bgLegalB ws = true), bgcPB w ≤
      ε * ∑ w ∈ bgcLen (h - a), bgcPB w := by
        refine mul_le_mul_of_nonneg_left ?_ hε
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun w _ _ => bgcPB_nonneg w
    _ = ε := by rw [bgcb_sum_pb_one, mul_one]

/-! ## Markers -/

theorem bgcBE_ge_false (n : ℕ) (x : Bool) {F : List Bool → ℝ}
    (hF : ∀ l : List Bool, l.length = n + 1 → 0 ≤ F l) :
    bgBinTrans x false * bgcBE n false (fun l => F (false :: l)) ≤ bgcBE (n + 1) x F := by
  simp only [bgcBE]
  have : 0 ≤ bgBinTrans x true * bgcBE n true (fun l => F (true :: l)) :=
    mul_nonneg (bgcb_trans_nonneg _ _) (bgcBE_nonneg fun l hl => hF _ (by simp [hl]))
  linarith

theorem bgcBE_ge_true (n : ℕ) (x : Bool) {F : List Bool → ℝ}
    (hF : ∀ l : List Bool, l.length = n + 1 → 0 ≤ F l) :
    bgBinTrans x true * bgcBE n true (fun l => F (true :: l)) ≤ bgcBE (n + 1) x F := by
  simp only [bgcBE]
  have : 0 ≤ bgBinTrans x false * bgcBE n false (fun l => F (false :: l)) :=
    mul_nonneg (bgcb_trans_nonneg _ _) (bgcBE_nonneg fun l hl => hF _ (by simp [hl]))
  linarith

/-- The marker `01000` has conditional probability at least `φ^{−5}` after any digit. -/
theorem bgcb_mark_prob (x : Bool) :
    (φ ^ 5)⁻¹ ≤ bgcBE 6 x (fun l => if l.take 5 = bgcMark then 1 else 0) := by
  have hφ := Real.goldenRatio_pos
  have hφ1 := Real.one_lt_goldenRatio
  set F : List Bool → ℝ := fun l => if l.take 5 = bgcMark then 1 else 0
  have hF : ∀ l : List Bool, 0 ≤ F l := fun l => by simp only [F]; split_ifs <;> norm_num
  have e5 : bgcBE 1 false (fun l => F (false :: true :: false :: false :: false :: l)) = 1 := by
    simp [bgcBE, F, bgcMark]
    exact bgcb_trans_sum false
  have s1 := bgcBE_ge_false 5 x (F := F) (fun l _ => hF l)
  have s2 := bgcBE_ge_true 4 false (F := fun l => F (false :: l)) (fun l _ => hF _)
  have s3 := bgcBE_ge_false 3 true (F := fun l => F (false :: true :: l)) (fun l _ => hF _)
  have s4 := bgcBE_ge_false 2 false (F := fun l => F (false :: true :: false :: l)) (fun l _ => hF _)
  have s5 := bgcBE_ge_false 1 false
    (F := fun l => F (false :: true :: false :: false :: l)) (fun l _ => hF _)
  rw [e5] at s5
  have t0 : 0 ≤ bgBinTrans x false := bgcb_trans_nonneg _ _
  have hx : φ⁻¹ ≤ bgBinTrans x false := by
    cases x
    · simp [bgBinTrans]
    · simp only [bgBinTrans]; exact inv_le_one_of_one_le₀ hφ1.le
  have tFT : bgBinTrans false true = (φ ^ 2)⁻¹ := by simp [bgBinTrans]
  have tTF : bgBinTrans true false = 1 := rfl
  have tFF : bgBinTrans false false = φ⁻¹ := by simp [bgBinTrans]
  rw [tFT] at s2; rw [tTF] at s3; rw [tFF] at s4 s5
  have hp : 0 < φ⁻¹ := inv_pos.mpr hφ
  have hp2 : 0 < (φ ^ 2)⁻¹ := by positivity
  calc (φ ^ 5)⁻¹ = φ⁻¹ * ((φ ^ 2)⁻¹ * (1 * (φ⁻¹ * (φ⁻¹ * 1)))) := by
        have : φ ^ 5 = φ * (φ ^ 2 * (φ * φ)) := by ring
        rw [this, mul_inv, mul_inv, mul_inv]; ring
    _ ≤ bgBinTrans x false * ((φ ^ 2)⁻¹ * (1 * (φ⁻¹ * (φ⁻¹ * 1)))) := by gcongr
    _ ≤ bgBinTrans x false * ((φ ^ 2)⁻¹ * (1 * (φ⁻¹ *
          bgcBE 2 false (fun l => F (false :: true :: false :: false :: l))))) := by gcongr
    _ ≤ bgBinTrans x false * ((φ ^ 2)⁻¹ * (1 *
          bgcBE 3 false (fun l => F (false :: true :: false :: l)))) := by gcongr
    _ ≤ bgBinTrans x false * ((φ ^ 2)⁻¹ * bgcBE 4 true (fun l => F (false :: true :: l))) := by
          gcongr
    _ ≤ bgBinTrans x false * bgcBE 5 false (fun l => F (false :: l)) := by gcongr
    _ ≤ bgcBE 6 x F := s1

theorem bgcb_block_eq {l1 l2 : List Bool} {s : ℕ} (hl : l1.length = s + 6) :
    ((l1 ++ l2).drop s).take 5 = (l1.drop s).take 5 := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem bgcb_block_shift {l1 l2 : List Bool} {s : ℕ} (hl : l1.length = s + 6) (k : ℕ) :
    ((l1 ++ l2).drop (s + 6 * (k + 1))).take 5 = (l2.drop (6 * k)).take 5 := by
  rw [show s + 6 * (k + 1) = l1.length + 6 * k by rw [hl]; ring, List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append,
    show l1.length + 6 * k - l1.length = 6 * k by omega]

/-- Paper: `cllt:bgcompare`, proof: "disjoint blocks, each a mark with conditional
probability at least `φ^{−5}`": the probability that none of `K` blocks of five digits at the
offsets `s, s + 6, …` is a marker is at most `(1 − φ^{−5})^K`. -/
theorem bgcb_marker (K : ℕ) : ∀ (s n : ℕ) (x : Bool), s + 6 * K ≤ n →
    bgcBE n x (fun l => ∏ k ∈ Finset.range K,
      (if (l.drop (s + 6 * k)).take 5 = bgcMark then (0 : ℝ) else 1)) ≤ (1 - (φ ^ 5)⁻¹) ^ K := by
  have hq0 : 0 ≤ 1 - (φ ^ 5)⁻¹ := by
    have := Real.one_lt_goldenRatio
    have : (φ ^ 5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ this.le)
    linarith
  induction K with
  | zero =>
    intro s n x _
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero]
    rw [bgcBE_const]
  | succ K ih =>
    intro s n x hsn
    obtain ⟨n', rfl⟩ : ∃ n', n = (s + 6) + n' := ⟨n - (s + 6), by omega⟩
    rw [bgcBE_split]
    set G : List Bool → ℝ := fun l => ∏ k ∈ Finset.range K,
      (if (l.drop (0 + 6 * k)).take 5 = bgcMark then (0 : ℝ) else 1)
    set B : List Bool → ℝ := fun l => if (l.drop s).take 5 = bgcMark then (0 : ℝ) else 1
    have hG : ∀ y, bgcBE n' y G ≤ (1 - (φ ^ 5)⁻¹) ^ K := fun y => ih 0 n' y (by omega)
    have hB0 : ∀ l, 0 ≤ B l := fun l => by simp only [B]; split_ifs <;> norm_num
    have step : bgcBE (s + 6) x (fun l1 => bgcBE n' (bgcLastB x l1) (fun l2 =>
        ∏ k ∈ Finset.range (K + 1),
          (if ((l1 ++ l2).drop (s + 6 * k)).take 5 = bgcMark then (0 : ℝ) else 1))) ≤
        bgcBE (s + 6) x (fun l1 => B l1 * (1 - (φ ^ 5)⁻¹) ^ K) := by
      refine bgcBE_mono fun l1 hl1 => ?_
      have : (fun l2 => ∏ k ∈ Finset.range (K + 1),
          (if ((l1 ++ l2).drop (s + 6 * k)).take 5 = bgcMark then (0 : ℝ) else 1)) =
          fun l2 => B l1 * G l2 := by
        funext l2
        rw [Finset.prod_range_succ']
        simp only [B, G, mul_zero, add_zero, zero_add]
        rw [bgcb_block_eq hl1]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [bgcb_block_shift hl1 k]
      rw [this, bgcBE_smul]
      exact mul_le_mul_of_nonneg_left (hG _) (hB0 l1)
    refine step.trans ?_
    have hmark : (φ ^ 5)⁻¹ ≤ bgcBE (s + 6) x (fun l => 1 - B l) := by
      rw [bgcBE_split]
      have : ∀ l1 : List Bool, l1.length = s →
          bgcBE 6 (bgcLastB x l1) (fun l2 => 1 - B (l1 ++ l2)) =
            bgcBE 6 (bgcLastB x l1) (fun l => if l.take 5 = bgcMark then 1 else 0) := by
        intro l1 hl1
        refine bgcBE_congr fun l2 _ => ?_
        simp only [B]
        rw [show s = l1.length from hl1.symm, List.drop_left]
        split_ifs <;> norm_num
      calc (φ ^ 5)⁻¹ = bgcBE s x (fun _ => (φ ^ 5)⁻¹) := (bgcBE_const _ _ _).symm
        _ ≤ _ := bgcBE_mono fun l1 hl1 => by rw [this l1 hl1]; exact bgcb_mark_prob _
    have hsplit : bgcBE (s + 6) x (fun l1 => B l1 * (1 - (φ ^ 5)⁻¹) ^ K) =
        (1 - bgcBE (s + 6) x (fun l => 1 - B l)) * (1 - (φ ^ 5)⁻¹) ^ K := by
      have e1 : (fun l1 => B l1 * (1 - (φ ^ 5)⁻¹) ^ K) =
          fun l1 => (1 - (φ ^ 5)⁻¹) ^ K * (1 + (-1) * (1 - B l1)) := by funext l1; ring
      rw [e1, bgcBE_smul, bgcBE_add, bgcBE_const, bgcBE_smul]; ring
    rw [hsplit]
    calc (1 - bgcBE (s + 6) x (fun l => 1 - B l)) * (1 - (φ ^ 5)⁻¹) ^ K ≤
        (1 - (φ ^ 5)⁻¹) * (1 - (φ ^ 5)⁻¹) ^ K :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0 K)
      _ = (1 - (φ ^ 5)⁻¹) ^ (K + 1) := by ring

theorem bgcb_window_block {ws : List Bool} {s R q : ℕ} (hq : q + 5 ≤ 2 * R) :
    (((ws.drop s).take (2 * R)).drop q).take 5 = (ws.drop (s + q)).take 5 := by
  rw [List.drop_take, List.take_take, List.drop_drop, show min 5 (2 * R - q) = 5 by omega]

open Classical in
/-- The failure indicator of the marking rule on a window. -/
def bgcFailInd (R : ℕ) (ws : List Bool) : ℝ := if BgcSucc R ws then 0 else 1

theorem bgcFailInd_nonneg (R : ℕ) (ws : List Bool) : 0 ≤ bgcFailInd R ws := by
  unfold bgcFailInd; split_ifs <;> norm_num

theorem bgcFailInd_le_one (R : ℕ) (ws : List Bool) : bgcFailInd R ws ≤ 1 := by
  unfold bgcFailInd; split_ifs <;> norm_num

theorem bgcb_fail_le {R s : ℕ} (hR : Even R) (ws : List Bool) :
    bgcFailInd R ((ws.drop s).take (2 * R)) ≤
      (∏ k ∈ Finset.range (R / 6 - 1),
        (if (ws.drop (s + 6 * k)).take 5 = bgcMark then (0 : ℝ) else 1)) +
      ∏ k ∈ Finset.range (R / 6 - 1),
        (if (ws.drop (s + (R - 2) + 6 * k)).take 5 = bgcMark then (0 : ℝ) else 1) := by
  have hP : ∀ (f : ℕ → Prop) [DecidablePred f],
      0 ≤ ∏ k ∈ Finset.range (R / 6 - 1), (if f k then (0 : ℝ) else 1) :=
    fun f _ => Finset.prod_nonneg fun k _ => by split_ifs <;> norm_num
  unfold bgcFailInd
  split_ifs with hs
  · exact add_nonneg (hP _) (hP _)
  · by_cases h1 : ∃ k < R / 6 - 1, (ws.drop (s + 6 * k)).take 5 = bgcMark
    · by_cases h2 : ∃ k < R / 6 - 1, (ws.drop (s + (R - 2) + 6 * k)).take 5 = bgcMark
      · exfalso; apply hs
        obtain ⟨k, hk, hk1⟩ := h1
        obtain ⟨k', hk', hk1'⟩ := h2
        have hR6 : 6 * (R / 6) ≤ R := Nat.mul_div_le R 6
        refine ⟨⟨6 * k + 4, ?_, by omega, by omega, ?_⟩, ⟨R + 2 + 6 * k', ?_, by omega, by omega, ?_⟩⟩
        · exact ⟨3 * k + 2, by ring⟩
        · rw [show 6 * k + 4 - 4 = 6 * k by omega, bgcb_window_block (by omega)]; exact hk1
        · obtain ⟨r, hr⟩ := hR; exact ⟨r + 1 + 3 * k', by omega⟩
        · rw [show R + 2 + 6 * k' - 4 = (R - 2) + 6 * k' by omega, bgcb_window_block (by omega),
            ← add_assoc]
          exact hk1'
      · push_neg at h2
        have : ∏ k ∈ Finset.range (R / 6 - 1),
            (if (ws.drop (s + (R - 2) + 6 * k)).take 5 = bgcMark then (0 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun k hk => by rw [if_neg (h2 k (Finset.mem_range.mp hk))]
        rw [this]; linarith [hP (fun k => (ws.drop (s + 6 * k)).take 5 = bgcMark)]
    · push_neg at h1
      have : ∏ k ∈ Finset.range (R / 6 - 1),
          (if (ws.drop (s + 6 * k)).take 5 = bgcMark then (0 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun k hk => by rw [if_neg (h1 k (Finset.mem_range.mp hk))]
      rw [this]; linarith [hP (fun k => (ws.drop (s + (R - 2) + 6 * k)).take 5 = bgcMark)]

/-- Paper: `cllt:bgcompare`, proof, the failure of the marking rule under the stationary
binary chain: at most `2(1 − φ^{−5})^{R/6 − 1}` for a window of `2R` digits. -/
theorem bgcb_fail_stat {R s n : ℕ} (hR : Even R) (hsn : s + 2 * R ≤ n) :
    ∑ ws ∈ bgcLen n, bgcPB ws * bgcFailInd R ((ws.drop s).take (2 * R)) ≤
      2 * (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1) := by
  rw [bgcb_sum_pb]
  have hR6 : 6 * (R / 6) ≤ R := Nat.mul_div_le R 6
  have hx : ∀ x, bgcBE n x (fun ws => bgcFailInd R ((ws.drop s).take (2 * R))) ≤
      2 * (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1) := by
    intro x
    refine (bgcBE_mono fun ws _ => bgcb_fail_le hR ws).trans ?_
    rw [bgcBE_add]
    have h1 := bgcb_marker (R / 6 - 1) s n x (by omega)
    have h2 := bgcb_marker (R / 6 - 1) (s + (R - 2)) n x (by omega)
    linarith
  have h0 := bgcb_stat_nonneg false
  have h1 := bgcb_stat_nonneg true
  calc bgBinStat false * bgcBE n false (fun ws => bgcFailInd R ((ws.drop s).take (2 * R))) +
        bgBinStat true * bgcBE n true (fun ws => bgcFailInd R ((ws.drop s).take (2 * R))) ≤
      bgBinStat false * (2 * (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1)) +
        bgBinStat true * (2 * (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1)) := by gcongr <;> exact hx _
    _ = 2 * (1 - (φ ^ 5)⁻¹) ^ (R / 6 - 1) := by rw [← add_mul, bgcb_stat_sum, one_mul]

end GelfondSarnak.LocalLaws
