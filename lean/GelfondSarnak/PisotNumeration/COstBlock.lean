import GelfondSarnak.PisotNumeration.COstTorus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ostrowski blocks: circle digits of real points and the block estimate

Paper: c:ostrowski-detection, last sentence: two circle points whose digits agree on
`[k - B, k + B)` have images under `L_{k+U}` at distance `≤ C_A 2^{-(B-U)/2}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

variable {a : ℕ → ℕ} {A : ℕ}

lemma cost_prefixVal_prefixVal (hb : Bounded a A) {h h' : ℕ} (hh : h ≤ h') (v : ℕ) :
    prefixVal a h (prefixVal a h' v) = prefixVal a h v :=
  cost_value_congr h fun j hj => by
    rw [cost_digit_prefixVal hb, ite_eq_left (by omega)]

lemma cost_cellIndex_prefix (hb : Bounded a A) (h : ℕ) (x : ℝ) :
    ∀ k, cellIndex a h x = prefixVal a h (cellIndex a (h + k) x)
  | 0 => (cost_prefixVal_of_lt hb (cost_cellIndex_spec hb h x).1).symm
  | k + 1 => by
    obtain ⟨hu, hx⟩ := cost_cellIndex_spec hb (h + k + 1) x
    have href := cost_refine hb hu hx
    have he := cost_cellIndex_eq hb (cost_prefixVal_lt hb _ _) href
    rw [cost_cellIndex_prefix hb h x k, he, cost_prefixVal_prefixVal hb (by omega),
      show h + (k + 1) = h + k + 1 by ring]

/-- The circle digits of `x` below `N` are the digits of its level-`N` cell index. -/
lemma cost_circDigit_eq (hb : Bounded a A) {i N : ℕ} (hi : i < N) (x : ℝ) :
    circDigit a i x = digit a i (cellIndex a N x) := by
  unfold circDigit
  obtain ⟨k, rfl⟩ : ∃ k, N = i + 1 + k := ⟨N - (i + 1), by omega⟩
  rw [cost_cellIndex_prefix hb (i + 1) x k, cost_digit_prefixVal hb, ite_eq_left (by omega)]

lemma cost_digit_le_A (hb : Bounded a A) (i v : ℕ) : digit a i v ≤ A := by
  obtain ⟨h0, hj⟩ := cost_digit_adm hb v
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have := hb.le 1 le_rfl; simp only at h0; omega
  · have := (hj i hi).1; have := hb.le (i + 1) (by omega); simp only at *; omega

lemma cost_sum_q_le (hb : Bounded a A) : ∀ m, ∑ i ∈ range m, q a i + 1 ≤ q a (m + 1)
  | 0 => by simpa using cost_q_pos hb 1
  | m + 1 => by
    rw [sum_range_succ]
    have ih := cost_sum_q_le hb m
    have : q a (m + 1) + q a m ≤ q a (m + 1 + 1) := by
      rw [show m + 1 + 1 = m + 2 from rfl, q_add_two]; have := hb.pos (m + 2) (by omega); nlinarith
    omega

lemma cost_q_two_pow (hb : Bounded a A) (j : ℕ) : ∀ m, 2 ^ m * q a j ≤ q a (j + 2 * m)
  | 0 => by simp
  | m + 1 => by
    have ih := cost_q_two_pow hb j m
    have := cost_two_mul_q_le hb (j + 2 * m)
    rw [pow_succ, show j + 2 * (m + 1) = j + 2 * m + 2 by ring]; nlinarith

/-- `q_j 2^{r/2} ≤ 2 q_{j+r}`. -/
lemma cost_q_ratio (hb : Bounded a A) (j r : ℕ) :
    (q a j : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 2) ≤ 2 * q a (j + r) := by
  have h1 := cost_q_two_pow hb j (r / 2)
  have h2 := cost_q_mono hb (show j + 2 * (r / 2) ≤ j + r by omega)
  have h3 : ((2 ^ (r / 2) * q a j : ℕ) : ℝ) ≤ q a (j + r) := by exact_mod_cast h1.trans h2
  push_cast at h3
  have h4 : (2 : ℝ) ^ ((r : ℝ) / 2) ≤ 2 * 2 ^ (r / 2) := by
    rw [← pow_succ', ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := Nat.div_add_mod r 2
    have : r % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have : (r : ℝ) ≤ 2 * ((r / 2 : ℕ) : ℝ) + 1 := by
      have : r ≤ 2 * (r / 2) + 1 := by omega
      exact_mod_cast this
    push_cast; linarith
  have hq := cost_q_pos_real hb j
  calc (q a j : ℝ) * (2 : ℝ) ^ ((r : ℝ) / 2) ≤ q a j * (2 * 2 ^ (r / 2)) := by gcongr
    _ = 2 * (2 ^ (r / 2) * q a j) := by ring
    _ ≤ 2 * q a (j + r) := by gcongr

lemma cost_J_abs_le (hb : Bounded a A) {h c : ℕ} (hc : c ≤ 1) {s : ℝ} (hs : s ∈ J a h c) :
    |s| ≤ tPrev a h := by
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have ht := cost_t_pos hb h
  have htp := cost_t_le_tPrev hb h
  rw [abs_le]
  by_cases he : Even h
  · rw [cost_J_even he] at hs; obtain ⟨h1, h2⟩ := hs; constructor <;> nlinarith
  · rw [cost_J_odd he] at hs; obtain ⟨h1, h2⟩ := hs; constructor <;> nlinarith

lemma cost_norm_bvec_le (hb : Bounded a A) (h : ℕ) : ‖bvec a h‖ ≤ 1 / q a h := by
  have hq := cost_q_pos_real hb h
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  fin_cases i
  · simp only [bvec, Real.norm_eq_abs]; simp
    rw [cost_abs_ePrev hb]; simpa using cost_tPrev_le hb h
  · simp only [bvec, Real.norm_eq_abs]; simp
    rw [cost_abs_e hb]; simpa using cost_t_le_inv_q hb h

lemma cost_norm_lvec_le (hb : Bounded a A) (h : ℕ) : ‖lvec a h‖ ≤ q a h := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i => ?_
  fin_cases i
  · simp [lvec]; exact_mod_cast cost_qPrev_le hb h
  · simp [lvec]

/-- Paper: c:ostrowski-detection, final sentence (block estimate). -/
theorem cost_block (hb : Bounded a A) (k B U : ℕ) (hUB : U < B) (x x' : ℝ)
    (hag : ∀ i, k ≤ i + B → i < k + B → circDigit a i x = circDigit a i x') :
    ∃ n : Fin 2 → ℤ, ‖x • lvec a (k + U) - x' • lvec a (k + U) - castZ2 n‖ ≤
      (2 * A * (A + 1) + 4) * (2 : ℝ) ^ (-(((B : ℝ) - U) / 2)) := by
  set N := k + B
  set H := k + U
  obtain ⟨hu, n, hn⟩ := cost_cellIndex_spec hb N x
  obtain ⟨hu', n', hn'⟩ := cost_cellIndex_spec hb N x'
  set u := cellIndex a N x
  set u' := cellIndex a N x'
  set v : ℤ := (u : ℤ) - u'
  obtain ⟨m0, hm0⟩ := cost_torus_lift (a := a) H v
  refine ⟨(n - n') • lInt a H - m0, ?_⟩
  set s := x - alpha a * u - n
  set s' := x' - alpha a * u' - n'
  have hs := cost_J_abs_le hb (cost_cflag_le _ _) hn
  have hs' := cost_J_abs_le hb (cost_cflag_le _ _) hn'
  have hid : x • lvec a H - x' • lvec a H - castZ2 ((n - n') • lInt a H - m0) =
      (v : ℝ) • bvec a H + (s - s') • lvec a H := by
    have hm0' := hm0
    funext i
    have hmi := congrFun hm0' i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmi
    fin_cases i <;>
    · simp [castZ2, lInt, lvec, bvec, s, s', v, Matrix.vecHead, Matrix.vecTail] at hmi ⊢
      linear_combination (-1 : ℝ) * hmi
  rw [hid]
  -- the size of `v`
  set m := k - B
  have hvsum : (v : ℝ) = ∑ i ∈ range m, ((digit a i u : ℝ) - digit a i u') * q a i := by
    have h1 := cost_value_digit hb hu
    have h2 := cost_value_digit hb hu'
    unfold value at h1 h2
    have hmN : m ≤ N := by omega
    have h1' : (u : ℝ) = ∑ i ∈ range N, (digit a i u : ℝ) * q a i := by exact_mod_cast h1.symm
    have h2' : (u' : ℝ) = ∑ i ∈ range N, (digit a i u' : ℝ) * q a i := by exact_mod_cast h2.symm
    have e1 : (v : ℝ) = ∑ i ∈ range N, ((digit a i u : ℝ) - digit a i u') * q a i := by
      have : (v : ℝ) = (u : ℝ) - u' := by simp [v]
      rw [this, h1', h2', ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e1, ← sum_range_add_sum_Ico _ hmN]
    have : ∑ i ∈ Ico m N, ((digit a i u : ℝ) - digit a i u') * q a i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
      have := hag i (by omega) hi2
      rw [cost_circDigit_eq hb hi2, cost_circDigit_eq hb hi2] at this
      rw [this]; ring
    rw [this, add_zero]
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hvle : |(v : ℝ)| ≤ A * ∑ i ∈ range m, (q a i : ℝ) := by
    rw [hvsum, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (cost_q_pos_real hb i)]
    have h1 : (digit a i u : ℝ) ≤ A := by exact_mod_cast cost_digit_le_A hb i u
    have h2 : (digit a i u' : ℝ) ≤ A := by exact_mod_cast cost_digit_le_A hb i u'
    have h3 : (0 : ℝ) ≤ digit a i u := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ digit a i u' := Nat.cast_nonneg _
    have : |(digit a i u : ℝ) - digit a i u'| ≤ A := by rw [abs_le]; constructor <;> linarith
    exact mul_le_mul_of_nonneg_right this (cost_q_pos_real hb i).le
  set ρ := (2 : ℝ) ^ (-(((B : ℝ) - U) / 2))
  have hρ : 0 < ρ := by positivity
  have hqH := cost_q_pos_real hb H
  have hqN := cost_q_pos_real hb N
  -- first term
  have hT1 : |(v : ℝ)| * ‖bvec a H‖ ≤ 2 * A * (A + 1) * ρ := by
    have hb1 := cost_norm_bvec_le hb H
    rcases Nat.lt_or_ge k (B + 1) with hk | hk
    · have hm0 : m = 0 := by omega
      rw [hm0, sum_range_zero, mul_zero] at hvle
      have : |(v : ℝ)| = 0 := le_antisymm hvle (abs_nonneg _)
      rw [this, zero_mul]; positivity
    · have hS := cost_sum_q_le hb m
      have hS' : (∑ i ∈ range m, (q a i : ℝ)) ≤ (A + 1) * q a m := by
        have := cost_q_succ_le hb m
        have : ∑ i ∈ range m, q a i ≤ (A + 1) * q a m := by omega
        exact_mod_cast this
      have hrat := cost_q_ratio hb m (B + U)
      rw [show m + (B + U) = H by omega] at hrat
      have hexp : (2 : ℝ) ^ (-(((B + U : ℕ) : ℝ) / 2)) ≤ ρ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (0 : ℝ) ≤ U := Nat.cast_nonneg _
        push_cast; linarith
      have hinv : (2 : ℝ) ^ (((B + U : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (-(((B + U : ℕ) : ℝ) / 2)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      have hpow : 0 < (2 : ℝ) ^ (((B + U : ℕ) : ℝ) / 2) := by positivity
      have hqm := cost_q_pos_real hb m
      -- `q_m / q_H ≤ 2 ρ`
      have hmH : (q a m : ℝ) / q a H ≤ 2 * ρ := by
        rw [div_le_iff₀ hqH]
        calc (q a m : ℝ) = q a m * 2 ^ (((B + U : ℕ) : ℝ) / 2) *
              2 ^ (-(((B + U : ℕ) : ℝ) / 2)) := by rw [mul_assoc, hinv, mul_one]
          _ ≤ 2 * q a H * ρ := by gcongr
          _ = 2 * ρ * q a H := by ring
      calc |(v : ℝ)| * ‖bvec a H‖ ≤ (A * ((A + 1) * q a m)) * (1 / q a H) := by
            gcongr
            exact hvle.trans (by gcongr)
        _ = A * (A + 1) * (q a m / q a H) := by ring
        _ ≤ A * (A + 1) * (2 * ρ) := by gcongr
        _ = 2 * A * (A + 1) * ρ := by ring
  -- second term
  have hT2 : |s - s'| * ‖lvec a H‖ ≤ 4 * ρ := by
    have hl := cost_norm_lvec_le hb H
    have h1 := cost_tPrev_le hb N
    have hss : |s - s'| ≤ 2 / q a N := by
      have := abs_add_le s (-s')
      rw [abs_neg, ← sub_eq_add_neg] at this
      have : 2 / (q a N : ℝ) = 1 / q a N + 1 / q a N := by ring
      linarith
    have hrat := cost_q_ratio hb H (B - U)
    rw [show H + (B - U) = N by omega] at hrat
    have hBU : ((B - U : ℕ) : ℝ) = (B : ℝ) - U := by rw [Nat.cast_sub hUB.le]
    rw [hBU] at hrat
    have hinv : (2 : ℝ) ^ (((B : ℝ) - U) / 2) * ρ = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have hHN : (q a H : ℝ) / q a N ≤ 2 * ρ := by
      rw [div_le_iff₀ hqN]
      calc (q a H : ℝ) = q a H * 2 ^ (((B : ℝ) - U) / 2) * ρ := by rw [mul_assoc, hinv, mul_one]
        _ ≤ 2 * q a N * ρ := by gcongr
        _ = 2 * ρ * q a N := by ring
    calc |s - s'| * ‖lvec a H‖ ≤ (2 / q a N) * q a H := by gcongr
      _ = 2 * (q a H / q a N) := by ring
      _ ≤ 2 * (2 * ρ) := by gcongr
      _ = 4 * ρ := by ring
  calc ‖(v : ℝ) • bvec a H + (s - s') • lvec a H‖ ≤ ‖(v : ℝ) • bvec a H‖ + ‖(s - s') • lvec a H‖ :=
        norm_add_le _ _
    _ = |(v : ℝ)| * ‖bvec a H‖ + |s - s'| * ‖lvec a H‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * A * (A + 1) * ρ + 4 * ρ := add_le_add hT1 hT2
    _ = (2 * A * (A + 1) + 4) * ρ := by ring

end GelfondSarnak.PisotNumeration.COst
