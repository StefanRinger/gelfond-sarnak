import GelfondSarnak.PisotNumeration.COstDefs

/-!
# Ostrowski numeration: convergents, `α`, `t_j`

Basic facts on the convergents `p_j/q_j` and the signed errors `e_j = q_j α - p_j` for
`α = [0; a_1, a_2, …]` with `1 ≤ a_i ≤ A` (Paper: c:ostrowski-detection, first sentence).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

variable {a : ℕ → ℕ} {A : ℕ}

@[simp] lemma q_zero : q a 0 = 1 := rfl
@[simp] lemma q_one : q a 1 = a 1 := rfl
lemma q_add_two (j : ℕ) : q a (j + 2) = a (j + 2) * q a (j + 1) + q a j := rfl
@[simp] lemma p_zero : p a 0 = 0 := rfl
@[simp] lemma p_one : p a 1 = 1 := rfl
lemma p_add_two (j : ℕ) : p a (j + 2) = a (j + 2) * p a (j + 1) + p a j := rfl
@[simp] lemma qPrev_zero : qPrev a 0 = 0 := rfl
@[simp] lemma qPrev_succ (h : ℕ) : qPrev a (h + 1) = q a h := rfl
@[simp] lemma pPrev_zero : pPrev a 0 = 1 := rfl
@[simp] lemma pPrev_succ (h : ℕ) : pPrev a (h + 1) = p a h := rfl
@[simp] lemma ePrev_zero : ePrev a 0 = -1 := rfl
@[simp] lemma ePrev_succ (h : ℕ) : ePrev a (h + 1) = e a h := rfl
@[simp] lemma tPrev_zero : tPrev a 0 = 1 := rfl
@[simp] lemma tPrev_succ (h : ℕ) : tPrev a (h + 1) = t a h := rfl

/-- `q_{j+1} = a_{j+1} q_j + q_{j-1}` for all `j ≥ 0`. -/
lemma q_succ (j : ℕ) : q a (j + 1) = a (j + 1) * q a j + qPrev a j := by
  cases j with
  | zero => simp
  | succ j => rfl

/-- `p_{j+1} = a_{j+1} p_j + p_{j-1}` for all `j ≥ 0`. -/
lemma p_succ (j : ℕ) : p a (j + 1) = a (j + 1) * p a j + pPrev a j := by
  cases j with
  | zero => simp
  | succ j => rfl

lemma cost_q_pos (hb : Bounded a A) : ∀ j, 1 ≤ q a j
  | 0 => le_rfl
  | 1 => hb.pos 1 le_rfl
  | j + 2 => by
    rw [q_add_two]; have := cost_q_pos hb j; nlinarith [Nat.zero_le (a (j + 2) * q a (j + 1))]

lemma cost_q_mono_succ (hb : Bounded a A) (j : ℕ) : q a j ≤ q a (j + 1) := by
  rw [q_succ]
  have := hb.pos (j + 1) (by omega)
  nlinarith [Nat.zero_le (qPrev a j)]

lemma cost_q_mono (hb : Bounded a A) : Monotone (q a) :=
  monotone_nat_of_le_succ (cost_q_mono_succ hb)

lemma cost_qPrev_le (hb : Bounded a A) (j : ℕ) : qPrev a j ≤ q a j := by
  cases j with
  | zero => simp
  | succ j => exact cost_q_mono_succ hb j

lemma cost_q_ge (hb : Bounded a A) : ∀ j, j ≤ q a j
  | 0 => Nat.zero_le _
  | 1 => hb.pos 1 le_rfl
  | j + 2 => by
    rw [q_add_two]
    have h1 := cost_q_ge hb (j + 1)
    have h2 := cost_q_pos hb j
    have h3 := hb.pos (j + 2) (by omega)
    nlinarith

lemma cost_lt_q_succ (hb : Bounded a A) (v : ℕ) : v < q a (v + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self v) (cost_q_ge hb (v + 1))

lemma cost_two_mul_q_le (hb : Bounded a A) (j : ℕ) : 2 * q a j ≤ q a (j + 2) := by
  rw [q_add_two]
  have h1 := cost_q_mono_succ hb j
  have h3 := hb.pos (j + 2) (by omega)
  nlinarith

lemma cost_q_succ_le (hb : Bounded a A) (j : ℕ) : q a (j + 1) ≤ (A + 1) * q a j := by
  rw [q_succ]
  have h1 := hb.le (j + 1) (by omega)
  have h2 := cost_qPrev_le hb j
  nlinarith

lemma cost_p_le_q (hb : Bounded a A) : ∀ j, p a j ≤ q a j
  | 0 => Nat.zero_le _
  | 1 => hb.pos 1 le_rfl
  | j + 2 => by
    rw [q_add_two, p_add_two]
    have h1 := cost_p_le_q hb (j + 1)
    have h2 := cost_p_le_q hb j
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2

lemma cost_pPrev_le (hb : Bounded a A) (j : ℕ) : pPrev a j ≤ 1 + q a j := by
  cases j with
  | zero => simp
  | succ j =>
    simp only [pPrev_succ]; have := cost_p_le_q hb j; have := cost_q_mono_succ hb j; omega

/-- The determinant `p_{j+1} q_j - p_j q_{j+1} = (-1)^j`. -/
lemma cost_det : ∀ j : ℕ, (p a (j + 1) : ℤ) * q a j - p a j * q a (j + 1) = (-1) ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := cost_det j
    rw [show j + 1 + 1 = j + 2 from rfl, q_add_two, p_add_two]
    push_cast
    rw [pow_succ]
    linear_combination (-1 : ℤ) * ih

/-- `p_j q_{j-1} - p_{j-1} q_j = -(-1)^j`. -/
lemma cost_det_prev (j : ℕ) : (p a j : ℤ) * qPrev a j - pPrev a j * q a j = -(-1) ^ j := by
  cases j with
  | zero => simp
  | succ j =>
    simp only [qPrev_succ, pPrev_succ]
    have := cost_det (a := a) j
    rw [pow_succ]; linear_combination this

lemma cost_isCoprime (j : ℕ) : IsCoprime (q a j : ℤ) (p a j : ℤ) := by
  refine ⟨(-1) ^ j * p a (j + 1), -((-1) ^ j * q a (j + 1)), ?_⟩
  have h := cost_det (a := a) j
  have h2 : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  linear_combination ((-1 : ℤ) ^ j) * h + h2

/-- `p_{j+2} q_j - p_j q_{j+2} = (-1)^j a_{j+2}`. -/
lemma cost_det_two (j : ℕ) :
    (p a (j + 2) : ℤ) * q a j - p a j * q a (j + 2) = (-1) ^ j * a (j + 2) := by
  rw [q_add_two, p_add_two]; push_cast
  have := cost_det (a := a) j
  linear_combination (a (j + 2) : ℤ) * this

/-! ### Convergents and `α` -/

/-- The convergent `p_j / q_j`. -/
def conv (a : ℕ → ℕ) (j : ℕ) : ℝ := (p a j : ℝ) / q a j

lemma cost_q_pos_real (hb : Bounded a A) (j : ℕ) : (0 : ℝ) < q a j := by
  exact_mod_cast cost_q_pos hb j

/-- `p_j/q_j - p_k/q_k = (p_j q_k - p_k q_j)/(q_j q_k)`. -/
lemma cost_conv_sub (hb : Bounded a A) (j k : ℕ) :
    conv a j - conv a k = ((p a j : ℝ) * q a k - p a k * q a j) / (q a j * q a k) := by
  have hj := cost_q_pos_real hb j
  have hk := cost_q_pos_real hb k
  unfold conv; field_simp

lemma cost_conv_even_lt (hb : Bounded a A) (n : ℕ) : conv a (2 * n) < conv a (2 * n + 2) := by
  have h := cost_det_two (a := a) (2 * n)
  have hd : ((p a (2 * n + 2) : ℝ) * q a (2 * n) - p a (2 * n) * q a (2 * n + 2)) =
      a (2 * n + 2) := by
    have : ((-1 : ℤ) ^ (2 * n)) = 1 := by rw [pow_mul]; simp
    rw [this, one_mul] at h; exact_mod_cast h
  have ha : (1 : ℝ) ≤ a (2 * n + 2) := by exact_mod_cast hb.pos (2 * n + 2) (by omega)
  have h1 := cost_q_pos_real hb (2 * n)
  have h2 := cost_q_pos_real hb (2 * n + 2)
  have := cost_conv_sub hb (2 * n + 2) (2 * n)
  rw [hd] at this
  have : 0 < conv a (2 * n + 2) - conv a (2 * n) := by rw [this]; positivity
  linarith

lemma cost_conv_odd_lt (hb : Bounded a A) (n : ℕ) :
    conv a (2 * n + 3) < conv a (2 * n + 1) := by
  have h := cost_det_two (a := a) (2 * n + 1)
  have hd : ((p a (2 * n + 1 + 2) : ℝ) * q a (2 * n + 1) - p a (2 * n + 1) * q a (2 * n + 1 + 2)) =
      -a (2 * n + 1 + 2) := by
    have : ((-1 : ℤ) ^ (2 * n + 1)) = -1 := by rw [pow_succ, pow_mul]; simp
    rw [this] at h
    have h' : (p a (2 * n + 1 + 2) : ℤ) * q a (2 * n + 1) - p a (2 * n + 1) * q a (2 * n + 1 + 2) =
        -(a (2 * n + 1 + 2) : ℤ) := by linarith
    exact_mod_cast h'
  have ha : (1 : ℝ) ≤ a (2 * n + 1 + 2) := by exact_mod_cast hb.pos _ (by omega)
  have h1 := cost_q_pos_real hb (2 * n + 1)
  have h2 := cost_q_pos_real hb (2 * n + 1 + 2)
  have := cost_conv_sub hb (2 * n + 1 + 2) (2 * n + 1)
  rw [hd] at this
  have : conv a (2 * n + 1 + 2) - conv a (2 * n + 1) < 0 := by
    rw [this]; apply div_neg_of_neg_of_pos <;> nlinarith
  have e : 2 * n + 1 + 2 = 2 * n + 3 := by ring
  rw [e] at this; linarith

lemma cost_conv_even_lt_odd (hb : Bounded a A) (n : ℕ) : conv a (2 * n) < conv a (2 * n + 1) := by
  have h := cost_det (a := a) (2 * n)
  have hd : ((p a (2 * n + 1) : ℝ) * q a (2 * n) - p a (2 * n) * q a (2 * n + 1)) = 1 := by
    have : ((-1 : ℤ) ^ (2 * n)) = 1 := by rw [pow_mul]; simp
    rw [this] at h; exact_mod_cast h
  have h1 := cost_q_pos_real hb (2 * n)
  have h2 := cost_q_pos_real hb (2 * n + 1)
  have := cost_conv_sub hb (2 * n + 1) (2 * n)
  rw [hd] at this
  have : 0 < conv a (2 * n + 1) - conv a (2 * n) := by rw [this]; positivity
  linarith

lemma cost_conv_even_mono (hb : Bounded a A) : Monotone fun n => conv a (2 * n) :=
  monotone_nat_of_le_succ fun n => by
    have := cost_conv_even_lt hb n
    simp only [show 2 * (n + 1) = 2 * n + 2 by ring]; linarith

lemma cost_conv_odd_anti (hb : Bounded a A) : Antitone fun n => conv a (2 * n + 1) :=
  antitone_nat_of_succ_le fun n => by
    have := cost_conv_odd_lt hb n
    simp only [show 2 * (n + 1) + 1 = 2 * n + 3 by ring]; linarith

lemma cost_conv_even_le_odd (hb : Bounded a A) (n m : ℕ) :
    conv a (2 * n) ≤ conv a (2 * m + 1) := by
  have h1 := cost_conv_even_mono hb (le_max_left n m)
  have h2 := cost_conv_odd_anti hb (le_max_right n m)
  have h3 := cost_conv_even_lt_odd hb (max n m)
  simp only at h1 h2
  linarith

lemma cost_bdd (hb : Bounded a A) : BddAbove (Set.range fun n => conv a (2 * n)) :=
  ⟨conv a 1, by rintro _ ⟨n, rfl⟩; simpa using cost_conv_even_le_odd hb n 0⟩

lemma cost_alpha_eq : alpha a = ⨆ n : ℕ, conv a (2 * n) := rfl

lemma cost_conv_even_le_alpha (hb : Bounded a A) (n : ℕ) : conv a (2 * n) ≤ alpha a := by
  rw [cost_alpha_eq]; exact le_ciSup (cost_bdd hb) n

lemma cost_alpha_le_conv_odd (hb : Bounded a A) (m : ℕ) : alpha a ≤ conv a (2 * m + 1) := by
  rw [cost_alpha_eq]; exact ciSup_le fun n => cost_conv_even_le_odd hb n m

/-! ### The errors `e_j`, `t_j` -/

lemma cost_ePrev_eq (j : ℕ) : ePrev a j = qPrev a j * alpha a - pPrev a j := by
  cases j with
  | zero => simp
  | succ j => rfl

lemma cost_e_eq_sign (j : ℕ) : e a j = (-1) ^ j * t a j := by
  unfold t
  rw [← mul_assoc, ← mul_pow]; simp

lemma cost_tPrev_eq (j : ℕ) : tPrev a j = -(-1) ^ j * ePrev a j := by
  cases j with
  | zero => simp
  | succ j =>
    simp only [tPrev_succ, ePrev_succ, t, pow_succ]; ring

/-- `e_{j+1} = a_{j+1} e_j + e_{j-1}`. -/
lemma cost_e_succ (j : ℕ) : e a (j + 1) = a (j + 1) * e a j + ePrev a j := by
  rw [cost_ePrev_eq]; unfold e
  rw [q_succ, p_succ]; push_cast; ring

lemma cost_t_pos (hb : Bounded a A) (j : ℕ) : 0 < t a j := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' j
  · have h1 := cost_conv_even_lt hb n
    have h2 := cost_conv_even_le_alpha hb (n + 1)
    rw [show 2 * (n + 1) = 2 * n + 2 by ring] at h2
    have hq := cost_q_pos_real hb (2 * n)
    have : conv a (2 * n) < alpha a := by linarith
    unfold conv at this
    rw [div_lt_iff₀ hq] at this
    unfold t e
    rw [pow_mul]; simp; linarith
  · have h1 := cost_conv_odd_lt hb n
    have h2 := cost_alpha_le_conv_odd hb (n + 1)
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring] at h2
    have hq := cost_q_pos_real hb (2 * n + 1)
    have : alpha a < conv a (2 * n + 1) := by linarith
    unfold conv at this
    rw [lt_div_iff₀ hq] at this
    unfold t e
    rw [pow_succ, pow_mul]; simp; linarith

lemma cost_tPrev_pos (hb : Bounded a A) (j : ℕ) : 0 < tPrev a j := by
  cases j with
  | zero => simp
  | succ j => exact cost_t_pos hb j

/-- `t_{j-1} = a_{j+1} t_j + t_{j+1}`. -/
lemma cost_t_rec (j : ℕ) : tPrev a j = a (j + 1) * t a j + t a (j + 1) := by
  rw [cost_tPrev_eq]
  have h := cost_e_succ (a := a) j
  unfold t; rw [h, pow_succ]; ring

/-- `q_j t_{j-1} + q_{j-1} t_j = 1`. -/
lemma cost_qt (j : ℕ) : (q a j : ℝ) * tPrev a j + qPrev a j * t a j = 1 := by
  rw [cost_tPrev_eq, cost_ePrev_eq]
  have hd := cost_det_prev (a := a) j
  have hd' : ((p a j : ℝ) * qPrev a j - pPrev a j * q a j) = -(-1) ^ j := by exact_mod_cast hd
  have hs : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  unfold t e
  linear_combination (-(-1 : ℝ) ^ j) * hd' + hs

lemma cost_t_lt (hb : Bounded a A) (j : ℕ) : t a j < 1 / q a (j + 1) := by
  have h := cost_qt (a := a) (j + 1)
  simp only [tPrev_succ, qPrev_succ] at h
  have := cost_t_pos hb (j + 1)
  have hq := cost_q_pos_real hb j
  have hq1 := cost_q_pos_real hb (j + 1)
  rw [lt_div_iff₀ hq1]; nlinarith

lemma cost_tPrev_le (hb : Bounded a A) (j : ℕ) : tPrev a j ≤ 1 / q a j := by
  have h := cost_qt (a := a) j
  have := cost_t_pos hb j
  have hq := cost_q_pos_real hb j
  have hq0 : (0 : ℝ) ≤ qPrev a j := Nat.cast_nonneg _
  rw [le_div_iff₀ hq]; nlinarith

lemma cost_t_le_inv_q (hb : Bounded a A) (j : ℕ) : t a j ≤ 1 / q a j := by
  have h1 := cost_t_lt hb j
  have h2 : (q a j : ℝ) ≤ q a (j + 1) := by exact_mod_cast cost_q_mono_succ hb j
  have hq := cost_q_pos_real hb j
  have : 1 / (q a (j + 1) : ℝ) ≤ 1 / q a j := one_div_le_one_div_of_le hq h2
  linarith

lemma cost_t_succ_lt (hb : Bounded a A) (j : ℕ) : t a (j + 1) < t a j := by
  have h := cost_t_rec (a := a) (j + 1)
  simp only [tPrev_succ] at h
  have h1 := cost_t_pos hb (j + 1)
  have h2 := cost_t_pos hb (j + 2)
  have ha : (1 : ℝ) ≤ a (j + 1 + 1) := by exact_mod_cast hb.pos _ (by omega)
  nlinarith

lemma cost_t_le_tPrev (hb : Bounded a A) (j : ℕ) : t a j < tPrev a j := by
  cases j with
  | zero =>
    have h := cost_t_rec (a := a) 0
    simp only [tPrev_zero] at h
    have h1 := cost_t_pos hb 0
    have h2 := cost_t_pos hb 1
    have ha : (1 : ℝ) ≤ a (0 + 1) := by exact_mod_cast hb.pos _ (by omega)
    simp only [tPrev_zero]; nlinarith
  | succ j => exact cost_t_succ_lt hb j

/-- `t_{j-1} ≥ 1/(2 q_j)`. -/
lemma cost_tPrev_ge (hb : Bounded a A) (j : ℕ) : 1 / (2 * (q a j : ℝ)) ≤ tPrev a j := by
  have h := cost_qt (a := a) j
  have h1 := cost_t_le_tPrev hb j
  have hq := cost_q_pos_real hb j
  have hqp : (qPrev a j : ℝ) ≤ q a j := by exact_mod_cast cost_qPrev_le hb j
  have hq0 : (0 : ℝ) ≤ qPrev a j := Nat.cast_nonneg _
  have ht := cost_t_pos hb j
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma cost_abs_e (hb : Bounded a A) (j : ℕ) : |e a j| = t a j := by
  rw [cost_e_eq_sign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (cost_t_pos hb j)]

lemma cost_abs_ePrev (hb : Bounded a A) (j : ℕ) : |ePrev a j| = tPrev a j := by
  cases j with
  | zero => simp
  | succ j => exact cost_abs_e hb j

lemma cost_alpha_eq_t0 : t a 0 = alpha a := by simp [t, e]

/-- Paper: c:ostrowski-detection. The Diophantine bound `|lα - u| ≥ [4(A+1)|l|]^{-1}`. -/
lemma cost_dioph (hb : Bounded a A) (l : ℤ) (hl : l ≠ 0) (u : ℤ) :
    1 / (4 * ((A : ℝ) + 1) * |(l : ℝ)|) ≤ |l * alpha a - u| := by
  classical
  set L := l.natAbs with hL
  have hL1 : 1 ≤ L := by omega
  have hex : ∃ j, 2 * L ≤ q a j := ⟨2 * L, cost_q_ge hb _⟩
  set j := Nat.find hex with hj
  have hjq : 2 * L ≤ q a j := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0; rw [h0] at hjq; simp at hjq; omega
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hmin : q a i < 2 * L := by
    have := Nat.find_min hex (show i < j by omega)
    omega
  have hqj := cost_q_succ_le hb i
  rw [← hi] at hqj
  -- nonvanishing of `l p_j - u q_j`
  have hne : (l * p a j - u * q a j : ℤ) ≠ 0 := by
    intro h0
    have hdvd : (q a j : ℤ) ∣ l * p a j := ⟨u, by linarith⟩
    have := (cost_isCoprime (a := a) j).dvd_of_dvd_mul_right hdvd
    have hle := Int.le_of_dvd (by omega) (Int.dvd_natAbs.mpr this)
    omega
  have hge : (1 : ℝ) ≤ |((l * p a j - u * q a j : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have habsl : |(l : ℝ)| = L := by rw [hL, Nat.cast_natAbs, Int.cast_abs]
  have hqpos := cost_q_pos_real hb j
  have hqL : (2 * L : ℝ) ≤ q a j := by exact_mod_cast hjq
  have hte : |(l : ℝ) * e a j| ≤ 1 / 2 := by
    rw [abs_mul, habsl, cost_abs_e hb]
    have := cost_t_le_inv_q hb j
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    calc (L : ℝ) * t a j ≤ L * (1 / q a j) := by gcongr
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hqpos]; linarith
  have hkey : (q a j : ℝ) * (l * alpha a - u) =
      ((l * p a j - u * q a j : ℤ) : ℝ) + l * e a j := by
    unfold e; push_cast; ring
  have h3 : (1 / 2 : ℝ) ≤ |(q a j : ℝ) * (l * alpha a - u)| := by
    rw [hkey]
    have := abs_sub_abs_le_abs_sub (((l * p a j - u * q a j : ℤ) : ℝ)) (-(l * e a j))
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have h2 : (1 / 2 : ℝ) ≤ q a j * |l * alpha a - u| := by
    rwa [abs_mul, abs_of_pos hqpos] at h3
  have hqi : (q a j : ℝ) ≤ (A + 1) * q a i := by exact_mod_cast hqj
  have hqi2 : (q a i : ℝ) < 2 * L := by exact_mod_cast hmin
  have hA : (0 : ℝ) < A + 1 := by positivity
  rw [habsl, div_le_iff₀ (by positivity)]
  have hx : 0 ≤ |l * alpha a - u| := abs_nonneg _
  have h4 : (q a j : ℝ) * |l * alpha a - u| ≤ ((A + 1) * (2 * L)) * |l * alpha a - u| :=
    mul_le_mul_of_nonneg_right (by nlinarith) hx
  nlinarith

end GelfondSarnak.PisotNumeration.COst
