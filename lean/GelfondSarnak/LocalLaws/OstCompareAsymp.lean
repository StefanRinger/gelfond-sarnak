import GelfondSarnak.LocalLaws.OstMomAsymp
import GelfondSarnak.LocalLaws.OstSample

/-!
# (cllt:o-compare), the asymptotic inequalities

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions": "Finally `D log K = O((log L)^6)
= o(w)` and `D log A_* = o(log K)`. These estimates prove (cllt:o-compare)." The inequalities
are written in `y = log L` and hold from some `L₀` on.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

theorem ost_D_le_sq {L : ℕ} : (ostDm L : ℝ) ≤ 2 * Real.log L ^ 2 + 2 := by
  unfold ostDm
  push_cast
  have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.log L ^ 2 by positivity)).le
  linarith

theorem ost_D_ge {L : ℕ} (hy : 0 < Real.log L) : (2 : ℝ) ≤ ostDm L := by
  unfold ostDm
  have : 1 ≤ ⌈Real.log L ^ 2⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
  push_cast
  have h1 : (1 : ℝ) ≤ ⌈Real.log L ^ 2⌉₊ := by exact_mod_cast this
  linarith

theorem ost_K_ge (L : ℕ) : Real.exp (Real.log L ^ 4) ≤ (ostKc L : ℝ) := Nat.le_ceil _

theorem ost_pow_exp {A : ℕ} (hA : 1 ≤ A) (D : ℕ) : (A : ℝ) ^ D = Real.exp (D * Real.log A) := by
  rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hA)]

/-- `x ≤ y^n` type comparison: `M y^k ≤ c y^n` for `y ≥ max 1 (M/c)`, `k + 1 ≤ n`. -/
theorem ost_poly_dom {M c : ℝ} (hc : 0 < c) {k n : ℕ} (hkn : k + 1 ≤ n) {y : ℝ}
    (hy1 : 1 ≤ y) (hyM : M / c ≤ y) : M * y ^ k ≤ c * y ^ n := by
  have h1 : M ≤ c * y := by rwa [div_le_iff₀ hc, mul_comm] at hyM
  have h2 : y ^ (k + 1) ≤ y ^ n := pow_le_pow_right₀ hy1 hkn
  have hyk : 0 ≤ y ^ k := by positivity
  calc M * y ^ k ≤ c * y * y ^ k := mul_le_mul_of_nonneg_right h1 hyk
    _ = c * y ^ (k + 1) := by ring
    _ ≤ c * y ^ n := mul_le_mul_of_nonneg_left h2 hc.le

/-- The smoothing error term: `A^D G D K^{−1/8} ≤ exp(−y⁴/16)/3`. -/
theorem ost_cmp_a {A : ℕ} (hA : 1 ≤ A) {G : ℝ} (hG : 0 < G) {L : ℕ} (hy1 : 1 ≤ Real.log L)
    (hyM : (|Real.log (3 * G)| + 4 * (1 + Real.log A)) * 16 ≤ Real.log L ^ 2) :
    (A : ℝ) ^ ostDm L * G * ostDm L * (ostKc L : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      Real.exp (-(Real.log L ^ 4 / 16)) / 3 := by
  set y := Real.log L
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast hA)
  have hD := ost_D_le_sq (L := L)
  have hD0 : (0 : ℝ) < ostDm L := by have := ost_D_ge (L := L) (by linarith); linarith
  have hK0 : (0 : ℝ) < ostKc L := lt_of_lt_of_le (Real.exp_pos _) (ost_K_ge L)
  -- `K^{-1/8} ≤ exp(-y⁴/8)`
  have hK8 : (ostKc L : ℝ) ^ (-(1 / 8 : ℝ)) ≤ Real.exp (-(y ^ 4 / 8)) := by
    calc (ostKc L : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (Real.exp (y ^ 4)) ^ (-(1 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (ost_K_ge L) (by norm_num)
      _ = Real.exp (-(y ^ 4 / 8)) := by rw [← Real.exp_mul]; congr 1; ring
  have hAD : (A : ℝ) ^ ostDm L ≤ Real.exp ((2 * y ^ 2 + 2) * Real.log A) := by
    rw [ost_pow_exp hA]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD hlogA)
  have hDexp : (ostDm L : ℝ) ≤ Real.exp (2 * y ^ 2 + 2) :=
    hD.trans ((Real.add_one_le_exp _).trans' (by linarith))
  calc (A : ℝ) ^ ostDm L * G * ostDm L * (ostKc L : ℝ) ^ (-(1 / 8 : ℝ))
      ≤ Real.exp ((2 * y ^ 2 + 2) * Real.log A) * G * Real.exp (2 * y ^ 2 + 2) *
          Real.exp (-(y ^ 4 / 8)) := by gcongr
    _ = Real.exp ((2 * y ^ 2 + 2) * Real.log A + Real.log (3 * G) + (2 * y ^ 2 + 2) -
          y ^ 4 / 8) / 3 := by
        have h3G : (0 : ℝ) < 3 * G := by positivity
        simp only [sub_eq_add_neg, Real.exp_add, Real.exp_log h3G]
        ring
    _ ≤ Real.exp (-(y ^ 4 / 16)) / 3 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
        have hlog3 : Real.log (3 * G) ≤ |Real.log (3 * G)| := le_abs_self _
        have h4 : y ^ 4 = y ^ 2 * y ^ 2 := by ring
        have hM : (|Real.log (3 * G)| + 4 * (1 + Real.log A)) * y ^ 2 ≤ y ^ 4 / 16 := by
          rw [h4]; nlinarith [abs_nonneg (Real.log (3 * G))]
        nlinarith [abs_nonneg (Real.log (3 * G))]

/-- `2K + 1 ≤ exp(3 + y⁴)`. -/
theorem ost_2K1_le (L : ℕ) : 2 * (ostKc L : ℝ) + 1 ≤ Real.exp (3 + Real.log L ^ 4) := by
  have hK := ost_K_le L
  have hK1 := ost_K_one L
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h3 : Real.exp (3 + Real.log L ^ 4) = Real.exp 2 * Real.exp (1 + Real.log L ^ 4) := by
    rw [← Real.exp_add]; ring_nf
  rw [h3]
  have : 0 ≤ Real.exp (1 + Real.log L ^ 4) := (Real.exp_pos _).le
  nlinarith

/-- The frequency error term: `A^D G D (2K+1)^{2D+3} e^{−cw} ≤ exp(−y⁴/16)/3`. -/
theorem ost_cmp_b {A : ℕ} (hA : 1 ≤ A) {G c : ℝ} (hG : 0 < G) (hc : 0 < c) {L : ℕ}
    (hy1 : 1 ≤ Real.log L)
    (hyM : (4 * Real.log A + 49 + |Real.log (3 * G)|) / c ≤ Real.log L ^ 2) :
    (A : ℝ) ^ ostDm L * G * ostDm L * (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3) *
        Real.exp (-(c * ostW L)) ≤ Real.exp (-(Real.log L ^ 4 / 16)) / 3 := by
  set y := Real.log L
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast hA)
  have hD := ost_D_le_sq (L := L)
  have hDexp : (ostDm L : ℝ) ≤ Real.exp (2 * y ^ 2 + 2) :=
    hD.trans ((Real.add_one_le_exp _).trans' (by linarith))
  have hAD : (A : ℝ) ^ ostDm L ≤ Real.exp ((2 * y ^ 2 + 2) * Real.log A) := by
    rw [ost_pow_exp hA]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD hlogA)
  have hKp : (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3) ≤
      Real.exp ((4 * y ^ 2 + 7) * (3 + y ^ 4)) := by
    calc (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3)
        ≤ Real.exp (3 + y ^ 4) ^ (2 * ostDm L + 3) := by
          gcongr; exact ost_2K1_le L
      _ = Real.exp ((2 * ostDm L + 3 : ℕ) * (3 + y ^ 4)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((4 * y ^ 2 + 7) * (3 + y ^ 4)) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          push_cast; linarith
  have hw : Real.exp (-(c * ostW L)) ≤ Real.exp (-(c * y ^ 8)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (ost_w_ge L) hc.le
    linarith
  have h3G : (0 : ℝ) < 3 * G := by positivity
  calc (A : ℝ) ^ ostDm L * G * ostDm L * (2 * (ostKc L : ℝ) + 1) ^ (2 * ostDm L + 3) *
        Real.exp (-(c * ostW L))
      ≤ Real.exp ((2 * y ^ 2 + 2) * Real.log A) * G * Real.exp (2 * y ^ 2 + 2) *
          Real.exp ((4 * y ^ 2 + 7) * (3 + y ^ 4)) * Real.exp (-(c * y ^ 8)) := by
        gcongr
    _ = Real.exp ((2 * y ^ 2 + 2) * Real.log A + Real.log (3 * G) + (2 * y ^ 2 + 2) +
          (4 * y ^ 2 + 7) * (3 + y ^ 4) + -(c * y ^ 8)) / 3 := by
        simp only [Real.exp_add, Real.exp_log h3G]
        ring
    _ ≤ Real.exp (-(y ^ 4 / 16)) / 3 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
        have hy4 : y ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ hy1 (by norm_num)
        have hy6 : y ^ 4 ≤ y ^ 6 := pow_le_pow_right₀ hy1 (by norm_num)
        have hy06 : 1 ≤ y ^ 6 := le_trans hy2 (hy4.trans hy6)
        have hlog3 : Real.log (3 * G) ≤ |Real.log (3 * G)| := le_abs_self _
        have hM : 4 * Real.log A + 49 + |Real.log (3 * G)| ≤ c * y ^ 2 := by
          have := (div_le_iff₀ hc).mp hyM; linarith
        have h8 : c * y ^ 8 = (c * y ^ 2) * y ^ 6 := by ring
        have hM6 : (4 * Real.log A + 49 + |Real.log (3 * G)|) * y ^ 6 ≤ c * y ^ 8 := by
          rw [h8]; exact mul_le_mul_of_nonneg_right hM (by positivity)
        have e1 : (2 * y ^ 2 + 2) * Real.log A ≤ 4 * y ^ 6 * Real.log A := by
          apply mul_le_mul_of_nonneg_right _ hlogA; nlinarith
        have e2 : Real.log (3 * G) ≤ |Real.log (3 * G)| * y ^ 6 := by
          nlinarith [abs_nonneg (Real.log (3 * G))]
        have e3 : 2 * y ^ 2 + 2 ≤ 4 * y ^ 6 := by nlinarith
        have e4 : (4 * y ^ 2 + 7) * (3 + y ^ 4) ≤ 44 * y ^ 6 := by
          have : y ^ 2 * y ^ 4 = y ^ 6 := by ring
          nlinarith
        have e5 : y ^ 4 / 16 ≤ y ^ 6 := by nlinarith
        nlinarith

/-- The term of the negative inputs: `A^D G e^{−L/C} ≤ exp(−y⁴/16)/3`. -/
theorem ost_cmp_c {A : ℕ} (hA : 1 ≤ A) {G C : ℝ} (hG : 0 < G) (hC : 0 < C) {L : ℕ}
    (hL0 : (0 : ℝ) < L) (hy1 : 1 ≤ Real.log L)
    (hyM : 120 * C * (4 * Real.log A + 1 + |Real.log (3 * G)|) ≤ Real.log L) :
    (A : ℝ) ^ ostDm L * G * Real.exp (-(L / C)) ≤ Real.exp (-(Real.log L ^ 4 / 16)) / 3 := by
  set y := Real.log L
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast hA)
  have hD := ost_D_le_sq (L := L)
  have hAD : (A : ℝ) ^ ostDm L ≤ Real.exp ((2 * y ^ 2 + 2) * Real.log A) := by
    rw [ost_pow_exp hA]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD hlogA)
  have hLe : (L : ℝ) = Real.exp y := (Real.exp_log hL0).symm
  have h3G : (0 : ℝ) < 3 * G := by positivity
  calc (A : ℝ) ^ ostDm L * G * Real.exp (-(L / C))
      ≤ Real.exp ((2 * y ^ 2 + 2) * Real.log A) * G * Real.exp (-(L / C)) := by gcongr
    _ = Real.exp ((2 * y ^ 2 + 2) * Real.log A + Real.log (3 * G) + -(L / C)) / 3 := by
        simp only [Real.exp_add, Real.exp_log h3G]
        ring
    _ ≤ Real.exp (-(y ^ 4 / 16)) / 3 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
        have hy4 : y ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ hy1 (by norm_num)
        have hy04 : 1 ≤ y ^ 4 := le_trans hy2 hy4
        have hexp := Real.pow_div_factorial_le_exp (x := y) (by linarith) 5
        have hf : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
        rw [hf] at hexp
        set M := 4 * Real.log A + 1 + |Real.log (3 * G)|
        have hM0 : 0 ≤ M := by positivity
        have hy5 : y ^ 5 = y * y ^ 4 := by ring
        -- `L/C ≥ y⁵/(120 C) ≥ M y⁴`
        have hLC : M * y ^ 4 ≤ L / C := by
          rw [le_div_iff₀ hC, hLe]
          have h1 : 120 * C * M * y ^ 4 ≤ y ^ 5 := by
            rw [hy5]; exact mul_le_mul_of_nonneg_right hyM (by positivity)
          have h2 : y ^ 5 / 120 ≤ Real.exp y := hexp
          nlinarith
        have e1 : (2 * y ^ 2 + 2) * Real.log A ≤ 4 * y ^ 4 * Real.log A := by
          apply mul_le_mul_of_nonneg_right _ hlogA; nlinarith
        have e2 : Real.log (3 * G) ≤ |Real.log (3 * G)| * y ^ 4 := by
          nlinarith [abs_nonneg (Real.log (3 * G)), le_abs_self (Real.log (3 * G))]
        have e5 : y ^ 4 / 16 ≤ y ^ 4 := by nlinarith
        have hMy : M * y ^ 4 = 4 * y ^ 4 * Real.log A + y ^ 4 + |Real.log (3 * G)| * y ^ 4 := by
          simp only [M]; ring
        nlinarith

/-- `1/N ≤ 18 e^{−L/(2C)}` for the sample size `N ≥ X/(9 log X)` and `L ≤ C log X`. -/
theorem ost_N_inv_le (prime : Bool) {X : ℝ} (hX : 3 ≤ X) {C : ℝ} (hC : 0 < C) {L : ℕ}
    (hL : (L : ℝ) ≤ C * Real.log X) :
    1 / ((ostSample prime X).card : ℝ) ≤ 18 * Real.exp (-(L / (2 * C))) := by
  have hX0 : 0 < X := by linarith
  have hlow := ost_card_lower prime hX
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hN0 : (0 : ℝ) < (ostSample prime X).card := by
    rcases Nat.eq_zero_or_pos (ostSample prime X).card with h | h
    · rw [h] at hlow; simp at hlow; linarith
    · exact_mod_cast h
  have hsq : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hlogsq : Real.log X ≤ 2 * Real.sqrt X := by
    have h1 := Real.log_le_sub_one_of_pos hsq
    have h2 : Real.log X = 2 * Real.log (Real.sqrt X) := by
      rw [Real.log_sqrt hX0.le]; ring
    linarith
  have hsqX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have hsqe : Real.exp (L / (2 * C)) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX0]
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpos : 0 < Real.exp (L / (2 * C)) := Real.exp_pos _
  rw [Real.exp_neg, div_le_iff₀ hN0]
  -- `1 ≤ 18 e^{−L/(2C)} N`, from `X ≤ 9 log X N ≤ 18 √X N`
  have h1 : Real.sqrt X ≤ 18 * (ostSample prime X).card := by
    have : X ≤ 18 * Real.sqrt X * (ostSample prime X).card := by nlinarith
    nlinarith
  rw [mul_comm 18, mul_assoc, inv_mul_eq_div, le_div_iff₀ hpos, one_mul]
  nlinarith

end GelfondSarnak.LocalLaws
