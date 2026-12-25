import GelfondSarnak.PisotNumeration.COstBlock
import GelfondSarnak.PisotNumeration.COstStatement

/-!
# Ostrowski two-torus cells: tiling and reading

Paper: c:ostrowski-cell. The parallelograms `b_h v + l_h u`, `M - 1/2 ≤ v < M + R - 1/2`,
`u ∈ J_{h,c}`, of the words on `[lo, h)` tile `𝕋²`, and `L_h x` lies in the cell of a word iff
the circle digits of `x` on `[lo, h)` are this word. The proof uses the linear form
`H_h(x, y) = (-1)^{h-1}(q_h x - q_{h-1} y)`, which is one on `b_h`, zero on `l_h`, and maps `ℤ²`
onto `ℤ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### Digit sequences: zeroing and concatenation -/

lemma cost_adm_zeroing {d d' : ℕ → ℕ} (hd : Admissible a d) (hz : ∀ j, d' j = d j ∨ d' j = 0)
    (hb : Bounded a A) : Admissible a d' := by
  refine ⟨?_, fun j hj => ?_⟩
  · rcases hz 0 with h | h <;> rw [h]
    · exact hd.1
    · exact hb.pos 1 le_rfl
  · obtain ⟨h1, h2⟩ := hd.2 j hj
    have hpos := hb.pos (j + 1) (by omega)
    rcases hz j with h | h <;> rw [h]
    · refine ⟨h1, fun hja => ?_⟩
      rcases hz (j - 1) with h' | h' <;> rw [h']
      exact h2 hja
    · exact ⟨Nat.zero_le _, fun hja => by omega⟩

/-- The value `∑_{lo ≤ i < h} d_i(U) q_i` of the word of `U` on `[lo, h)`. -/
def topVal (a : ℕ → ℕ) (lo h U : ℕ) : ℕ := ∑ i ∈ Ico lo h, digit a i U * q a i

lemma cost_topVal_digits (hb : Bounded a A) {lo h U : ℕ} (_hU : U < q a h) :
    topVal a lo h U < q a h ∧
      ∀ j, digit a j (topVal a lo h U) = if lo ≤ j ∧ j < h then digit a j U else 0 := by
  classical
  set d' : ℕ → ℕ := fun j => if lo ≤ j ∧ j < h then digit a j U else 0 with hd'
  have hadm : Admissible a d' := cost_adm_zeroing (cost_digit_adm hb U)
    (fun j => by simp only [hd']; split_ifs <;> simp) hb
  have hsupp : SupportedBelow d' h := fun j hj => by simp only [hd']; rw [ite_eq_right (by omega)]
  have hval : value a d' h = topVal a lo h U := by
    unfold value topVal
    by_cases hlo : lo ≤ h
    · rw [← sum_range_add_sum_Ico _ hlo]
      have e1 : ∑ j ∈ range lo, d' j * q a j = 0 :=
        sum_eq_zero fun j hj => by
          simp only [hd']; rw [ite_eq_right (by have := mem_range.mp hj; omega), zero_mul]
      rw [e1, zero_add]
      exact sum_congr rfl fun j hj => by
        obtain ⟨h1, h2⟩ := mem_Ico.mp hj; simp only [hd']; rw [ite_eq_left ⟨h1, h2⟩]
    · rw [Ico_eq_empty (by omega), sum_empty]
      exact sum_eq_zero fun j hj => by
        simp only [hd']; rw [ite_eq_right (by have := mem_range.mp hj; omega), zero_mul]
  have huniq := cost_digit_unique hb hadm hsupp
  rw [hval] at huniq
  exact ⟨hval ▸ cost_value_lt hb hadm h, fun j => congrFun huniq j⟩

lemma cost_topWords_mem (_hb : Bounded a A) {lo h U : ℕ} (hU : U < q a h) :
    topVal a lo h U ∈ topWords a lo h := ⟨U, hU, rfl⟩

/-- Concatenation of a word on `[lo, h)` and a lower completion. -/
lemma cost_concat (hb : Bounded a A) {lo h M w : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h)
    (hM : M ∈ topWords a lo h) (hw : w < lowerCount a lo M) :
    M + w < q a h ∧ ∀ i, digit a i (M + w) = if i < lo then digit a i w else digit a i M := by
  classical
  obtain ⟨U, hU, rfl⟩ := hM
  change w < lowerCount a lo (topVal a lo h U) at hw
  change topVal a lo h U + w < q a h ∧ ∀ i, digit a i (topVal a lo h U + w) =
    if i < lo then digit a i w else digit a i (topVal a lo h U)
  obtain ⟨hMq, hMd⟩ := cost_topVal_digits (lo := lo) hb hU
  set M := topVal a lo h U
  have hwlo : w < q a lo := by
    unfold lowerCount at hw; split_ifs at hw
    · exact lt_of_lt_of_le hw (cost_qPrev_le hb lo)
    · exact hw
  set D : ℕ → ℕ := fun i => if i < lo then digit a i w else digit a i M with hD
  obtain ⟨hw0, hwj⟩ := cost_digit_adm hb w
  obtain ⟨hM0, hMj⟩ := cost_digit_adm hb M
  have hadm : Admissible a D := by
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [hD]; rw [ite_eq_left (by omega)]; exact hw0
    · by_cases hjlo : j < lo
      · simp only [hD]; rw [ite_eq_left hjlo, ite_eq_left (by omega)]; exact hwj j hj
      · simp only [hD]; rw [ite_eq_right hjlo]
        obtain ⟨h1, h2⟩ := hMj j hj
        refine ⟨h1, fun hja => ?_⟩
        by_cases hjeq : j = lo
        · subst hjeq
          rw [ite_eq_left (by omega)]
          have hR : lowerCount a j M = qPrev a j := by unfold lowerCount; rw [ite_eq_left hja]
          rw [hR] at hw
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          simp only [qPrev_succ] at hw
          exact cost_digit_ge hb hw (by omega)
        · rw [ite_eq_right (by omega)]; exact h2 hja
  have hsupp : SupportedBelow D h := fun j hj => by
    simp only [hD]; rw [ite_eq_right (by omega)]; exact cost_digit_ge hb hMq hj
  have hval : value a D h = M + w := by
    unfold value
    rw [← sum_range_add_sum_Ico _ hloh.le]
    have e1 : ∑ j ∈ range lo, D j * q a j = w := by
      rw [← cost_value_digit hb hwlo]; unfold value
      exact sum_congr rfl fun j hj => by simp only [hD]; rw [ite_eq_left (mem_range.mp hj)]
    have e2 : ∑ j ∈ Ico lo h, D j * q a j = M := by
      have h1 := cost_value_digit hb hMq
      unfold value at h1
      rw [← sum_range_add_sum_Ico _ hloh.le] at h1
      have : ∑ j ∈ range lo, digit a j M * q a j = 0 := sum_eq_zero fun j hj => by
        rw [hMd j, ite_eq_right (by have := mem_range.mp hj; omega), zero_mul]
      rw [this, zero_add] at h1
      rw [← h1]
      exact sum_congr rfl fun j hj => by
        simp only [hD]; rw [ite_eq_right (by have := (mem_Ico.mp hj).1; omega)]
    rw [e1, e2, add_comm]
  have huniq := cost_digit_unique hb hadm hsupp
  rw [hval] at huniq
  exact ⟨hval ▸ cost_value_lt hb hadm h, fun i => congrFun huniq i⟩

/-- `U = M + w` with `M` the word of `U` on `[lo, h)` and `w < R` its lower part. -/
lemma cost_decomp (hb : Bounded a A) {lo h U : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h)
    (hU : U < q a h) :
    U = topVal a lo h U + prefixVal a lo U ∧ prefixVal a lo U < lowerCount a lo (topVal a lo h U) := by
  refine ⟨?_, ?_⟩
  · have h1 := cost_value_digit hb hU
    unfold value at h1
    rw [← sum_range_add_sum_Ico _ hloh.le] at h1
    unfold topVal prefixVal value; beta_reduce at h1 ⊢; omega
  · obtain ⟨-, hMd⟩ := cost_topVal_digits (lo := lo) hb hU
    unfold lowerCount
    rw [hMd lo, ite_eq_left (show lo ≤ lo ∧ lo < h from ⟨le_rfl, hloh⟩)]
    split_ifs with hmax
    · obtain ⟨i, rfl⟩ : ∃ i, lo = i + 1 := ⟨lo - 1, by omega⟩
      have h0 := ((cost_digit_adm hb U).2 (i + 1) (by omega)).2 hmax
      simp only [Nat.add_sub_cancel] at h0
      rw [qPrev_succ, cost_prefixVal_succ, h0, zero_mul, add_zero]
      exact cost_prefixVal_lt hb i U
    · exact cost_prefixVal_lt hb lo U

lemma cost_cflag_eq_of_digit {h X Y : ℕ} (h1 : 1 ≤ h) (hd : digit a (h - 1) X = digit a (h - 1) Y) :
    cflag a h X = cflag a h Y := by
  have : h ≠ 0 := by omega
  unfold cflag; simp only [this, ↓reduceIte, hd]

/-! ### The linear form `H_h` -/

/-- `H_h(y) = (-1)^{h-1}(q_h y₀ - q_{h-1} y₁)`. -/
def Hform (a : ℕ → ℕ) (h : ℕ) (y : Fin 2 → ℝ) : ℝ :=
  -(-1) ^ h * ((q a h : ℝ) * y 0 - qPrev a h * y 1)

lemma cost_Hform_b (h : ℕ) : Hform a h (bvec a h) = 1 := by
  have hd := cost_det_prev (a := a) h
  have hd' : ((p a h : ℝ) * qPrev a h - pPrev a h * q a h) = -(-1) ^ h := by exact_mod_cast hd
  have hs : ((-1 : ℝ) ^ h) * (-1) ^ h = 1 := by rw [← mul_pow]; simp
  simp only [Hform, bvec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [cost_ePrev_eq]; unfold e
  linear_combination (-(-1 : ℝ) ^ h) * hd' + hs

lemma cost_Hform_l (h : ℕ) : Hform a h (lvec a h) = 0 := by
  simp only [Hform, lvec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

lemma cost_Hform_lin (h : ℕ) (v u : ℝ) (y : Fin 2 → ℝ) (n : Fin 2 → ℤ) :
    Hform a h (y - castZ2 n) = Hform a h y - Hform a h (castZ2 n) ∧
    Hform a h (v • bvec a h + u • lvec a h) = v := by
  constructor
  · simp only [Hform, Pi.sub_apply]; ring
  · have h1 := cost_Hform_b (a := a) h
    have h2 := cost_Hform_l (a := a) h
    simp only [Hform, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination v * h1 + u * h2

lemma cost_Hform_int (h : ℕ) (n : Fin 2 → ℤ) :
    Hform a h (castZ2 n) = ((-(-1) ^ h * ((q a h : ℤ) * n 0 - qPrev a h * n 1) : ℤ) : ℝ) := by
  simp [Hform, castZ2]

/-- A point with integral `H_h` lies on the closed curve `L_h(ℝ)` modulo `ℤ²`. -/
lemma cost_Hform_kernel (hb : Bounded a A) (h : ℕ) {Z : Fin 2 → ℝ} {m : ℤ}
    (hZ : Hform a h Z = m) : ∃ (x : ℝ) (n : Fin 2 → ℤ), Z = x • lvec a h + castZ2 n := by
  obtain ⟨c0, c1, hc⟩ := cost_coprime_q_qPrev (a := a) h
  set σ : ℤ := -(-1) ^ h
  have hσ : σ * σ = 1 := by simp only [σ, neg_mul_neg, ← mul_pow]; simp
  set n : Fin 2 → ℤ := ![σ * m * c0, -(σ * m * c1)]
  have hn : Hform a h (castZ2 n) = m := by
    rw [cost_Hform_int]
    have : (σ * ((q a h : ℤ) * n 0 - qPrev a h * n 1) : ℤ) = m := by
      simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination σ * σ * m * hc + m * hσ
    exact_mod_cast this
  have hq := cost_q_pos_real hb h
  set W := Z - castZ2 n
  have hW : Hform a h W = 0 := by rw [(cost_Hform_lin h 0 0 Z n).1, hZ, hn, sub_self]
  refine ⟨W 1 / q a h, n, ?_⟩
  have hσR : ((σ : ℤ) : ℝ) ≠ 0 := by simp [σ]
  have hW' : (q a h : ℝ) * W 0 = qPrev a h * W 1 := by
    simp only [Hform] at hW
    have : (-(-1 : ℝ) ^ h) ≠ 0 := by simp
    have := (mul_eq_zero.mp hW).resolve_left this
    linarith
  refine funext fun i => ?_
  fin_cases i
  · show Z 0 = W 1 / q a h * qPrev a h + (n 0 : ℝ)
    have : Z 0 = W 0 + n 0 := by simp [W, castZ2]
    rw [this]; field_simp; linarith
  · show Z 1 = W 1 / q a h * q a h + (n 1 : ℝ)
    have : Z 1 = W 1 + n 1 := by simp [W, castZ2]
    rw [this]; field_simp

/-- `L_h` is injective modulo `1`: if `X l_h ∈ ℤ²` then `X ∈ ℤ`. -/
lemma cost_lvec_int {h : ℕ} {X : ℝ} {n : Fin 2 → ℤ} (hX : X • lvec a h = castZ2 n) :
    ∃ k : ℤ, X = k := by
  obtain ⟨c0, c1, hc⟩ := cost_coprime_q_qPrev (a := a) h
  have h0 := congrFun hX 0
  have h1 := congrFun hX 1
  simp only [Pi.smul_apply, smul_eq_mul, lvec, castZ2, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  refine ⟨c0 * n 1 + c1 * n 0, ?_⟩
  have hcR : (c0 : ℝ) * q a h + c1 * qPrev a h = 1 := by exact_mod_cast hc
  push_cast
  rw [← h0, ← h1]
  linear_combination (-X) * hcR

lemma cost_Hform_sub_smul (h : ℕ) (y z : Fin 2 → ℝ) (t : ℝ) :
    Hform a h (y - t • z) = Hform a h y - t * Hform a h z := by
  simp only [Hform, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma cost_Hform_smul_l (h : ℕ) (x : ℝ) : Hform a h (x • lvec a h) = 0 := by
  have := cost_Hform_sub_smul (a := a) h 0 (lvec a h) (-x)
  simp only [neg_smul, sub_neg_eq_add, zero_add, cost_Hform_l, mul_zero, sub_zero] at this
  rw [this]; simp [Hform]

/-- A word value is its own top value. -/
lemma cost_topWords_self (hb : Bounded a A) {lo h M : ℕ} (hM : M ∈ topWords a lo h) :
    topVal a lo h M = M ∧ M < q a h ∧ ∀ j, (j < lo ∨ h ≤ j) → digit a j M = 0 := by
  obtain ⟨V, hV, hMV⟩ := hM
  have hMV' : M = topVal a lo h V := hMV
  rw [hMV']
  obtain ⟨hMq, hMd⟩ := cost_topVal_digits (lo := lo) hb hV
  refine ⟨?_, hMq, fun j hj => by rw [hMd j, ite_eq_right (by omega)]⟩
  have hh : ∀ j ∈ Ico lo h, digit a j (topVal a lo h V) * q a j = digit a j V * q a j :=
    fun j hj => by rw [hMd j, ite_eq_left (show lo ≤ j ∧ j < h from mem_Ico.mp hj)]
  exact sum_congr rfl hh

/-- Facts on `U = M + w` for a word `M` and a lower completion `w < R`. -/
lemma cost_concat_cflag (hb : Bounded a A) {lo h M w : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h)
    (hM : M ∈ topWords a lo h) (hw : w < lowerCount a lo M) :
    cflag a h (M + w) = cflag a h M :=
  cost_cflag_eq_of_digit (by omega) (by
    rw [(cost_concat hb hlo hloh hM hw).2 (h - 1), ite_eq_right (by omega)])

/-- The integer between `M - 1/2` and `M + R - 1/2` is `M + w` with `w < R`. -/
lemma cost_int_window {M R : ℕ} {W : ℤ} {v : ℝ} (hv1 : (M : ℝ) - 1 / 2 ≤ v)
    (hv2 : v < M + R - 1 / 2) (hW : W = ⌊v + 1 / 2⌋) :
    ∃ w : ℕ, w < R ∧ W = ((M + w : ℕ) : ℤ) := by
  have h1 : (M : ℤ) ≤ W := by rw [hW, Int.le_floor]; push_cast; linarith
  have h2 : W < (M + R : ℤ) := by
    rw [hW, Int.floor_lt]; push_cast; linarith
  refine ⟨(W - M).toNat, by omega, by push_cast; omega⟩

/-- Paper: c:ostrowski-cell (existence of a covering cell). -/
theorem cost_tile_exists (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h)
    (y : Fin 2 → ℝ) : ∃ M, M ∈ topWords a lo h ∧ ∃ n, y - castZ2 n ∈ torusCell a lo h M := by
  set τ := Hform a h y
  set w := ⌊τ + 1 / 2⌋
  set t := τ - w
  have ht1 : -(1 / 2) ≤ t := by have := Int.floor_le (τ + 1 / 2); simp only [t, w]; linarith
  have ht2 : t < 1 / 2 := by have := Int.lt_floor_add_one (τ + 1 / 2); simp only [t, w]; linarith
  have hZ : Hform a h (y - t • bvec a h) = w := by
    rw [cost_Hform_sub_smul, cost_Hform_b]; simp only [t]; ring
  obtain ⟨x, n, hZn⟩ := cost_Hform_kernel hb h hZ
  obtain ⟨hU, m0, hm0⟩ := cost_cellIndex_spec hb h x
  set U := cellIndex a h x
  obtain ⟨m1, hm1⟩ := cost_torus_lift (a := a) h U
  obtain ⟨hdec, hlt⟩ := cost_decomp hb hlo hloh hU
  set M := topVal a lo h U
  have hMw := cost_topWords_mem hb (lo := lo) hU
  have hcf := cost_concat_cflag hb hlo hloh hMw hlt
  rw [← hdec] at hcf
  refine ⟨M, hMw, n + m0 • lInt a h - m1, U + t, x - alpha a * U - m0, ?_, ?_, ?_, ?_⟩
  · have : (U : ℝ) = M + prefixVal a lo U := by exact_mod_cast hdec
    have : (0 : ℝ) ≤ prefixVal a lo U := Nat.cast_nonneg _
    linarith
  · have : (U : ℝ) = M + prefixVal a lo U := by exact_mod_cast hdec
    have : (prefixVal a lo U : ℝ) + 1 ≤ lowerCount a lo M := by exact_mod_cast hlt
    linarith
  · rw [← hcf]; exact hm0
  · funext i
    have e1 := congrFun hZn i
    have e2 := congrFun hm1 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, castZ2] at e1 e2 ⊢
    fin_cases i <;> simp [lInt, lvec] at e1 e2 ⊢ <;> linear_combination e1 - e2

/-- Paper: c:ostrowski-cell (uniqueness of the covering cell). -/
theorem cost_tile_unique (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h)
    (y : Fin 2 → ℝ) {M₁ M₂ : ℕ} (hM₁ : M₁ ∈ topWords a lo h) (hM₂ : M₂ ∈ topWords a lo h)
    {n₁ n₂ : Fin 2 → ℤ} (h₁ : y - castZ2 n₁ ∈ torusCell a lo h M₁)
    (h₂ : y - castZ2 n₂ ∈ torusCell a lo h M₂) : M₁ = M₂ := by
  obtain ⟨v₁, u₁, hv₁a, hv₁b, hu₁, he₁⟩ := h₁
  obtain ⟨v₂, u₂, hv₂a, hv₂b, hu₂, he₂⟩ := h₂
  -- `v₁ - v₂ ∈ ℤ`
  have hH₁ := congrArg (Hform a h) he₁
  have hH₂ := congrArg (Hform a h) he₂
  rw [(cost_Hform_lin h 0 0 y n₁).1, (cost_Hform_lin h v₁ u₁ y n₁).2, cost_Hform_int] at hH₁
  rw [(cost_Hform_lin h 0 0 y n₂).1, (cost_Hform_lin h v₂ u₂ y n₂).2, cost_Hform_int] at hH₂
  set k₁ : ℤ := -(-1) ^ h * ((q a h : ℤ) * n₁ 0 - qPrev a h * n₁ 1)
  set k₂ : ℤ := -(-1) ^ h * ((q a h : ℤ) * n₂ 0 - qPrev a h * n₂ 1)
  have hv : v₁ = v₂ + ((k₂ - k₁ : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨w₁, hw₁, hW₁⟩ := cost_int_window hv₁a hv₁b rfl
  obtain ⟨w₂, hw₂, hW₂⟩ := cost_int_window hv₂a hv₂b rfl
  have hW : ⌊v₁ + 1 / 2⌋ = ⌊v₂ + 1 / 2⌋ + (k₂ - k₁) := by
    rw [hv, show v₂ + ((k₂ - k₁ : ℤ) : ℝ) + 1 / 2 = (v₂ + 1 / 2) + ((k₂ - k₁ : ℤ) : ℝ) by ring,
      Int.floor_add_intCast]
  set t := v₁ - ⌊v₁ + 1 / 2⌋
  have ht : v₂ - ⌊v₂ + 1 / 2⌋ = t := by simp only [t]; rw [hW, hv]; push_cast; ring
  obtain ⟨hU₁, hd₁⟩ := cost_concat hb hlo hloh hM₁ hw₁
  obtain ⟨hU₂, hd₂⟩ := cost_concat hb hlo hloh hM₂ hw₂
  have hc₁ := cost_concat_cflag hb hlo hloh hM₁ hw₁
  have hc₂ := cost_concat_cflag hb hlo hloh hM₂ hw₂
  set U₁ := M₁ + w₁
  set U₂ := M₂ + w₂
  obtain ⟨m₁, hm₁⟩ := cost_torus_lift (a := a) h U₁
  obtain ⟨m₂, hm₂⟩ := cost_torus_lift (a := a) h U₂
  have hv₁ : v₁ = U₁ + t := by
    have : ((⌊v₁ + 1 / 2⌋ : ℤ) : ℝ) = ((U₁ : ℕ) : ℝ) := by rw [hW₁]; push_cast; rfl
    simp only [t]; rw [this]; ring
  have hv₂ : v₂ = U₂ + t := by
    have : ((⌊v₂ + 1 / 2⌋ : ℤ) : ℝ) = ((U₂ : ℕ) : ℝ) := by rw [hW₂]; push_cast; rfl
    rw [← ht, this]; ring
  -- the circle points
  have hX : (alpha a * U₁ + u₁ - alpha a * U₂ - u₂) • lvec a h =
      castZ2 (n₂ + m₂ - n₁ - m₁) := by
    funext i
    have e1 := congrFun he₁ i
    have e2 := congrFun he₂ i
    have f1 := congrFun hm₁ i
    have f2 := congrFun hm₂ i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, castZ2] at e1 e2 f1 f2 ⊢
    rw [hv₁] at e1; rw [hv₂] at e2
    push_cast
    linear_combination e2 - e1 + f2 - f1
  obtain ⟨k, hk⟩ := cost_lvec_int hX
  have hin₁ : inCell a h U₁ (alpha a * U₁ + u₁) := ⟨0, by rw [hc₁]; simpa using hu₁⟩
  have hin₂ : inCell a h U₂ (alpha a * U₁ + u₁) := ⟨k, by
    rw [hc₂]; convert hu₂ using 1; linarith⟩
  obtain ⟨_, _, huniq⟩ := cost_partition hb h (alpha a * U₁ + u₁)
  have hUU : U₁ = U₂ := (huniq _ ⟨hU₁, hin₁⟩).trans (huniq _ ⟨hU₂, hin₂⟩).symm
  -- the words agree
  obtain ⟨_, hq₁, hz₁⟩ := cost_topWords_self hb hM₁
  obtain ⟨_, hq₂, hz₂⟩ := cost_topWords_self hb hM₂
  have hdig : (fun j => digit a j M₁) = fun j => digit a j M₂ := by
    funext j
    by_cases hj : lo ≤ j ∧ j < h
    · have a1 := hd₁ j; have a2 := hd₂ j
      rw [ite_eq_right (by omega)] at a1 a2
      rw [← a1, ← a2, hUU]
    · rw [hz₁ j (by omega), hz₂ j (by omega)]
  rw [← cost_value_digit hb hq₁, ← cost_value_digit hb hq₂, hdig]

/-- Paper: c:ostrowski-cell (reading): `L_h x` lies in the cell of the word `M` on `[lo, h)`
iff the circle digits of `x` on `[lo, h)` are this word. -/
theorem cost_tile_read (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h) (x : ℝ)
    {M : ℕ} (hM : M ∈ topWords a lo h) :
    (∃ n, x • lvec a h - castZ2 n ∈ torusCell a lo h M) ↔
      ∀ i, lo ≤ i → i < h → circDigit a i x = digit a i M := by
  constructor
  · rintro ⟨n, v, u, hva, hvb, hu, he⟩
    have hH := congrArg (Hform a h) he
    rw [(cost_Hform_lin h 0 0 _ n).1, (cost_Hform_lin h v u 0 0).2, cost_Hform_int,
      cost_Hform_smul_l] at hH
    obtain ⟨w, hw, hW⟩ := cost_int_window hva hvb rfl
    have hvint : ⌊v + 1 / 2⌋ = (v : ℝ) ∨ True := Or.inr trivial
    clear hvint
    set kk : ℤ := -(-1) ^ h * ((q a h : ℤ) * n 0 - qPrev a h * n 1)
    have hvk : v = ((-kk : ℤ) : ℝ) := by push_cast; linarith
    have hfl : ⌊v + 1 / 2⌋ = -kk := by
      rw [hvk, Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hfl] at hW
    obtain ⟨hU, hd⟩ := cost_concat hb hlo hloh hM hw
    have hc := cost_concat_cflag hb hlo hloh hM hw
    set U := M + w
    have hvU : v = U := by rw [hvk, hW]; push_cast; rfl
    obtain ⟨m₁, hm₁⟩ := cost_torus_lift (a := a) h U
    have hX : (x - alpha a * U - u) • lvec a h = castZ2 (n + m₁) := by
      funext i
      have e1 := congrFun he i
      have f1 := congrFun hm₁ i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, castZ2] at e1 f1 ⊢
      rw [hvU] at e1
      push_cast
      linear_combination e1 + f1
    obtain ⟨k, hk⟩ := cost_lvec_int hX
    have hin : inCell a h U x := ⟨k, by rw [hc]; convert hu using 1; linarith⟩
    have hci := cost_cellIndex_eq hb hU hin
    intro i hi1 hi2
    rw [cost_circDigit_eq hb hi2, hci, hd i, ite_eq_right (by omega)]
  · intro hdig
    obtain ⟨hU, m₀, hm₀⟩ := cost_cellIndex_spec hb h x
    set U := cellIndex a h x
    obtain ⟨hdec, hlt⟩ := cost_decomp hb hlo hloh hU
    obtain ⟨hself, -, -⟩ := cost_topWords_self hb hM
    have htop : topVal a lo h U = M := by
      rw [← hself]; unfold topVal
      exact sum_congr rfl fun j hj => by
        obtain ⟨h1, h2⟩ := mem_Ico.mp hj
        rw [← hdig j h1 h2, cost_circDigit_eq hb h2]
    rw [htop] at hdec hlt
    have hc := cost_concat_cflag hb hlo hloh hM hlt
    rw [← hdec] at hc
    obtain ⟨m₁, hm₁⟩ := cost_torus_lift (a := a) h U
    refine ⟨m₀ • lInt a h - m₁, U, x - alpha a * U - m₀, ?_, ?_, ?_, ?_⟩
    · have : (U : ℝ) = M + prefixVal a lo U := by exact_mod_cast hdec
      have : (0 : ℝ) ≤ prefixVal a lo U := Nat.cast_nonneg _
      linarith
    · have : (U : ℝ) = M + prefixVal a lo U := by exact_mod_cast hdec
      have : (prefixVal a lo U : ℝ) + 1 ≤ lowerCount a lo M := by exact_mod_cast hlt
      linarith
    · rw [← hc]; exact hm₀
    · funext i
      have f1 := congrFun hm₁ i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, castZ2] at f1 ⊢
      fin_cases i <;> simp [lInt, lvec] at f1 ⊢ <;> linear_combination -f1

/-- Paper: c:ostrowski-cell, tiling and reading. -/
theorem cost_cell_tiling (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h) :
    (∀ y : Fin 2 → ℝ, ∃! M, M ∈ topWords a lo h ∧ ∃ n, y - castZ2 n ∈ torusCell a lo h M) ∧
    ∀ (x : ℝ) M, M ∈ topWords a lo h →
      ((∃ n, x • lvec a h - castZ2 n ∈ torusCell a lo h M) ↔
        ∀ i, lo ≤ i → i < h → circDigit a i x = digit a i M) := by
  refine ⟨fun y => ?_, fun x M hM => cost_tile_read hb hlo hloh x hM⟩
  obtain ⟨M, hM, n, hn⟩ := cost_tile_exists hb hlo hloh y
  exact ⟨M, ⟨hM, n, hn⟩, fun M' ⟨hM', n', hn'⟩ => cost_tile_unique hb hlo hloh y hM' hM hn' hn⟩

end GelfondSarnak.PisotNumeration.COst
