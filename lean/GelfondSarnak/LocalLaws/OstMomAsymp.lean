import GelfondSarnak.LocalLaws.OstStatements
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The size conditions behind (cllt:o-momphase)

Paper, Appendix `pisot-laws.tex`, proof of (cllt:o-momphase): "put `R = 2^{w/(100s)}` …
the perturbation `O(RDK2^{−w/2})` is negligible … `‖vη‖ > vRY^{−s}` for large `X`".
With `w = ⌈(log L)^8⌉`, `D = 2⌈(log L)²⌉`, `K = ⌈exp((log L)^4)⌉` and
`R = 2^{⌊w/(100s)⌋}`, for large `L`:

* `100s ≤ w`;
* `C D K² R^{s+2} < 2^{⌊w/2⌋}` (perturbations and the gap at `k = 0`);
* `C K R⁴ < exp(L/C')` (the gap at `k ≠ 0`, using `X ≥ exp(L/C')`);
* `L^m ≤ exp(c w)` (powers of `log X` against `R^{−c}`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

/-- `2^n = exp(n log 2)`. -/
theorem ost_two_pow_eq (n : ℕ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

theorem ost_y_le_pow {y : ℝ} (hy : 1 ≤ y) {n : ℕ} (hn : 1 ≤ n) : y ≤ y ^ n := by
  calc y = y ^ 1 := (pow_one y).symm
    _ ≤ y ^ n := pow_le_pow_right₀ hy hn

theorem ost_pow_mono {y : ℝ} (hy : 1 ≤ y) {m n : ℕ} (hmn : m ≤ n) : y ^ m ≤ y ^ n :=
  pow_le_pow_right₀ hy hmn

/-- The real inequalities in `y = log L`. -/
theorem ost_mom_real (s : ℕ) {C₂ C₅ C₁' c₃ : ℝ} (m : ℕ) (hC₁' : 0 < C₁') (hc₃ : 0 < c₃) :
    ∃ y₀ : ℝ, 3 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      |Real.log C₂| + 5 + 4 * y ^ 4 < 0.315 * y ^ 8 ∧
      |Real.log C₅| + 2 + 2 * y ^ 8 < Real.exp y / C₁' ∧
      (m : ℝ) * y ≤ c₃ * y ^ 8 ∧ (100 * s : ℝ) ≤ y ^ 8 := by
  set F : ℝ := (Nat.factorial 9 : ℝ)
  have hF : 0 < F := by positivity
  refine ⟨max 3 (max (10 * |Real.log C₂| + 10) (max (F * C₁' * (|Real.log C₅| + 5))
    (max ((m : ℝ) / c₃ + 1) (100 * s + 1)))), le_max_left _ _, fun y hy => ?_⟩
  have hy3 : 3 ≤ y := le_trans (le_max_left _ _) hy
  have hy1 : 1 ≤ y := by linarith
  have hyA : 10 * |Real.log C₂| + 10 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hyB : F * C₁' * (|Real.log C₅| + 5) ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hy
  have hyC : (m : ℝ) / c₃ + 1 ≤ y := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hy
  have hyD : (100 * s : ℝ) + 1 ≤ y := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hy
  have h8 : y ≤ y ^ 8 := ost_y_le_pow hy1 (by norm_num)
  have h48 : y ^ 4 * y ^ 4 = y ^ 8 := by ring
  have hy4 : 81 ≤ y ^ 4 := by
    have : (3 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy3 4
    norm_num at this; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `|log C₂| + 5 + 4y⁴ < 0.315 y⁸`
    have h1 : 5 + 4 * y ^ 4 ≤ 0.1 * y ^ 8 := by nlinarith
    have h2 : |Real.log C₂| ≤ 0.1 * y ^ 8 := by nlinarith [abs_nonneg (Real.log C₂)]
    have h3 : 0 < y ^ 8 := by positivity
    linarith
  · -- `e^y ≥ y⁹/9!`
    have he := Real.pow_div_factorial_le_exp (x := y) (by linarith) 9
    have hy9 : y ^ 9 = y * y ^ 8 := by ring
    rw [lt_div_iff₀ hC₁']
    have h1 : (|Real.log C₅| + 2 + 2 * y ^ 8) * C₁' < y ^ 9 / F := by
      rw [lt_div_iff₀ hF, hy9]
      have hy8 : 1 ≤ y ^ 8 := le_trans hy1 h8
      have hk : (|Real.log C₅| + 2 + 2 * y ^ 8) ≤ (|Real.log C₅| + 4) * y ^ 8 := by
        nlinarith [abs_nonneg (Real.log C₅)]
      have : (|Real.log C₅| + 4) * y ^ 8 * C₁' * F < y * y ^ 8 := by
        have hyB' : F * C₁' * (|Real.log C₅| + 4) < y := by
          have : F * C₁' * (|Real.log C₅| + 4) < F * C₁' * (|Real.log C₅| + 5) := by
            have : 0 < F * C₁' := by positivity
            nlinarith
          linarith
        have hy80 : 0 < y ^ 8 := by positivity
        nlinarith
      have hpos : 0 ≤ C₁' * F := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hk hpos]
    linarith
  · -- `m y ≤ c₃ y⁸`
    have hy7 : y ≤ y ^ 7 := ost_y_le_pow hy1 (by norm_num)
    have hm : (m : ℝ) / c₃ ≤ y ^ 7 := by linarith
    rw [div_le_iff₀ hc₃] at hm
    have : y ^ 8 = y ^ 7 * y := by ring
    rw [this]
    nlinarith
  · linarith

theorem ost_w_ge (L : ℕ) : Real.log L ^ 8 ≤ (ostW L : ℝ) := Nat.le_ceil _

theorem ost_w_le (L : ℕ) : (ostW L : ℝ) ≤ Real.log L ^ 8 + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

theorem ost_D_le {L : ℕ} (hL : 0 ≤ Real.log L) :
    (ostDm L : ℝ) ≤ Real.exp (2 + 2 * Real.log L) := by
  set y := Real.log L
  unfold ostDm
  push_cast
  have hc : (⌈y ^ 2⌉₊ : ℝ) ≤ y ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hey : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have hey2 : (y + 1) ^ 2 ≤ Real.exp y ^ 2 := pow_le_pow_left₀ (by linarith) hey 2
  have he2 : Real.exp (2 + 2 * y) = Real.exp 1 ^ 2 * Real.exp y ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hee : (2.7 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le.trans' (by norm_num)
  have hee2 : (7 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
  rw [he2]
  have : 0 ≤ Real.exp y ^ 2 := by positivity
  nlinarith

theorem ost_K_le (L : ℕ) : (ostKc L : ℝ) ≤ Real.exp (1 + Real.log L ^ 4) := by
  set y := Real.log L
  unfold ostKc
  have hc : (⌈Real.exp (y ^ 4)⌉₊ : ℝ) ≤ Real.exp (y ^ 4) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h1' : 1 ≤ Real.exp (y ^ 4) := Real.one_le_exp (by positivity)
  rw [Real.exp_add]
  have hee : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  nlinarith

theorem ost_K_one (L : ℕ) : (1 : ℝ) ≤ ostKc L := by
  unfold ostKc
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.ceil_pos.mpr (Real.exp_pos _)))

theorem ost_R_pow_le (s : ℕ) (w j : ℕ) :
    ((2 : ℝ) ^ (w / (100 * s))) ^ j ≤ Real.exp (j * w / (100 * s) * Real.log 2) := by
  have he₁r : ((w / (100 * s) : ℕ) : ℝ) ≤ w / (100 * s) := by
    have := Nat.cast_div_le (α := ℝ) (m := w) (n := 100 * s)
    push_cast at this; exact this
  rw [← pow_mul, ost_two_pow_eq]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  push_cast
  calc ((w / (100 * s) : ℕ) : ℝ) * j = j * ((w / (100 * s) : ℕ) : ℝ) := mul_comm _ _
    _ ≤ j * (w / (100 * s)) := mul_le_mul_of_nonneg_left he₁r (Nat.cast_nonneg _)
    _ = j * w / (100 * s) := by ring

theorem ost_frac_le (s : ℕ) (hs : 1 ≤ s) (w j : ℕ) (hj : j ≤ 4 * s) :
    (j : ℝ) * w / (100 * s) * Real.log 2 ≤ 0.03 * w := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hj' : (j : ℝ) ≤ 4 * s := by exact_mod_cast hj
  have hlog2 : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : (j : ℝ) * w / (100 * s) ≤ 4 * w / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h0 : 0 ≤ (j : ℝ) * w / (100 * s) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog2.le h0]

theorem ost_W2_ge (w : ℕ) : Real.exp (0.345 * w - 0.69) ≤ (2 : ℝ) ^ (w / 2) := by
  rw [ost_two_pow_eq]
  apply Real.exp_le_exp.mpr
  have hlog2' : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have : ((w / 2 : ℕ) : ℝ) ≥ w / 2 - 1 := by
    have h := Nat.lt_div_mul_add (a := w) (b := 2) (by norm_num)
    have : (w : ℝ) < (w / 2 : ℕ) * 2 + 2 := by exact_mod_cast h
    linarith
  have h0 : (0 : ℝ) ≤ ((w / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt 0 ((w : ℝ) / 2 - 1) with h | h
  · nlinarith
  · nlinarith

theorem ost_ineq_two (s : ℕ) (hs : 1 ≤ s) {C₂ : ℝ} (hC₂ : 0 < C₂) {L : ℕ}
    (hy1 : 1 ≤ Real.log L)
    (h1 : |Real.log C₂| + 5 + 4 * Real.log L ^ 4 < 0.315 * Real.log L ^ 8) :
    C₂ * (ostDm L : ℝ) * (ostKc L : ℝ) ^ 2 * ((2 : ℝ) ^ (ostW L / (100 * s))) ^ (s + 2) <
      (2 : ℝ) ^ (ostW L / 2) := by
  set y := Real.log L
  set w := ostW L
  have hw1 : y ^ 8 ≤ w := ost_w_ge L
  have hD := ost_D_le (L := L) (by linarith)
  have hK := ost_K_le L
  have hRs := (ost_R_pow_le s w (s + 2)).trans
    (Real.exp_le_exp.mpr (ost_frac_le s hs w (s + 2) (by omega)))
  have hLHS : C₂ * (ostDm L : ℝ) * (ostKc L : ℝ) ^ 2 * ((2 : ℝ) ^ (w / (100 * s))) ^ (s + 2) ≤
      Real.exp (Real.log C₂ + (2 + 2 * y) + 2 * (1 + y ^ 4) + 0.03 * w) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hC₂]
    have hK2 : (ostKc L : ℝ) ^ 2 ≤ Real.exp (2 * (1 + y ^ 4)) := by
      rw [show 2 * (1 + y ^ 4) = ((2 : ℕ) : ℝ) * (1 + y ^ 4) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith [ost_K_one L]) hK 2
    have hD0 : (0 : ℝ) ≤ ostDm L := Nat.cast_nonneg _
    gcongr
  refine lt_of_le_of_lt hLHS (lt_of_lt_of_le ?_ (ost_W2_ge w))
  apply Real.exp_lt_exp.mpr
  have hy4 : y ≤ y ^ 4 := ost_y_le_pow hy1 (by norm_num)
  have hlogC := le_abs_self (Real.log C₂)
  nlinarith

theorem ost_ineq_five (s : ℕ) (hs : 1 ≤ s) {C₅ C₁' : ℝ} (hC₅ : 0 < C₅)
    {L : ℕ} (hL0 : (0 : ℝ) < L) (hy1 : 1 ≤ Real.log L)
    (h2 : |Real.log C₅| + 2 + 2 * Real.log L ^ 8 < Real.exp (Real.log L) / C₁') :
    C₅ * (ostKc L : ℝ) * ((2 : ℝ) ^ (ostW L / (100 * s))) ^ 4 < Real.exp (L / C₁') := by
  set y := Real.log L
  set w := ostW L
  have hw2 : (w : ℝ) ≤ y ^ 8 + 1 := ost_w_le L
  have hK := ost_K_le L
  have hR4 := (ost_R_pow_le s w 4).trans
    (Real.exp_le_exp.mpr ((ost_frac_le s hs w 4 (by omega)).trans
      (by have : (0 : ℝ) ≤ w := Nat.cast_nonneg _; linarith : (0.03 : ℝ) * w ≤ 0.04 * w)))
  have hLHS : C₅ * (ostKc L : ℝ) * ((2 : ℝ) ^ (w / (100 * s))) ^ 4 ≤
      Real.exp (Real.log C₅ + (1 + y ^ 4) + 0.04 * w) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hC₅]
    gcongr
  refine lt_of_le_of_lt hLHS ?_
  have hLy : (L : ℝ) = Real.exp y := (Real.exp_log hL0).symm
  rw [hLy]
  apply Real.exp_lt_exp.mpr
  have hy48 : y ^ 4 ≤ y ^ 8 := ost_pow_mono hy1 (by norm_num)
  have hlogC := le_abs_self (Real.log C₅)
  have : Real.log C₅ + (1 + y ^ 4) + 0.04 * w ≤ |Real.log C₅| + 2 + 2 * y ^ 8 := by
    nlinarith
  linarith

/-- Paper: proof of (cllt:o-momphase), the size conditions for large `L`. -/
theorem ost_mom_eventually (s : ℕ) (hs : 1 ≤ s) {C₂ C₅ C₁' c₃ : ℝ} (m : ℕ) (hC₂ : 0 < C₂)
    (hC₅ : 0 < C₅) (hC₁' : 0 < C₁') (hc₃ : 0 < c₃) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      100 * s ≤ ostW L ∧
      C₂ * (ostDm L : ℝ) * (ostKc L : ℝ) ^ 2 * ((2 : ℝ) ^ (ostW L / (100 * s))) ^ (s + 2) <
        (2 : ℝ) ^ (ostW L / 2) ∧
      C₅ * (ostKc L : ℝ) * ((2 : ℝ) ^ (ostW L / (100 * s))) ^ 4 < Real.exp (L / C₁') ∧
      (L : ℝ) ^ m ≤ Real.exp (c₃ * ostW L) := by
  obtain ⟨y₀, hy₀3, hy₀⟩ := ost_mom_real s (C₂ := C₂) (C₅ := C₅) m hC₁' hc₃
  refine ⟨⌈Real.exp y₀⌉₊ + 3, by omega, fun L hL => ?_⟩
  have hLe : Real.exp y₀ ≤ L := by
    have := Nat.le_ceil (Real.exp y₀)
    have h2 : ((⌈Real.exp y₀⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : ⌈Real.exp y₀⌉₊ ≤ L)
    linarith
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hLe
  have hy : y₀ ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  obtain ⟨h1, h2, h3, h4⟩ := hy₀ (Real.log L) hy
  have hy1 : 1 ≤ Real.log L := by linarith
  refine ⟨?_, ost_ineq_two s hs hC₂ hy1 h1, ost_ineq_five s hs hC₅ hL0 hy1 h2, ?_⟩
  · have : (100 * s : ℝ) ≤ ostW L := h4.trans (ost_w_ge L)
    exact_mod_cast this
  · have hLy : (L : ℝ) ^ m = Real.exp (m * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log hL0]
    rw [hLy]
    apply Real.exp_le_exp.mpr
    have : c₃ * Real.log L ^ 8 ≤ c₃ * ostW L := mul_le_mul_of_nonneg_left (ost_w_ge L) hc₃.le
    linarith

end GelfondSarnak.LocalLaws
