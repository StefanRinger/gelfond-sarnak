import GelfondSarnak.Morphic.OAIExceptional
import GelfondSarnak.Morphic.OAITraceNumerics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Numerics for OAI Lemma 13.7

Numerics for OAI Lemma 13.7: the class bound of `sum_class_le` is at most `exp(−B^{1+ε/2})` for
large `B`.

OAI, Lemma 13.7, proof: "The other prime sums and all descriptions cost exp(O(B log² B)). Since
k log P₀ ≥ B^{1+ε}, their product satisfies (13.6)."

Lean form. With `L = log B`, each factor of the bound of `sum_class_le` is at most an
exponential: `2^n ≤ e^{3B}`, `(2A)^{nJ} ≤ e^{3CBL log(2A)}`, `(nJ+1)^{1+Jn} ≤ e^{4C(3C+2)BL²}`,
`D_max ≤ e^{CBL²}`, `max(1,v)^{nJ} ≤ e^{36CBL²}` (Mertens) and `β^K ≤ e^{−B^{1+ε}/2}` since
`β ≤ e^{−B^{1−ε}/2}` and `K ≥ B^{2ε}`. The positive exponents total at most
`K₁ B L² ≤ K₁ B^{1+ε/2}`, which is beaten by `B^{1+ε}/2 ≥ (K₁ + 1) B^{1+ε/2}`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-- `x^m = exp(m log x)` for `x > 0`. -/
theorem classNum_pow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (m : ℕ) :
    x ^ m = Real.exp (m * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

/-- Six nonnegative factors, each bounded by an exponential. -/
theorem classNum_mul_six_le_exp {p₁ p₂ p₃ p₄ p₅ p₆ e₁ e₂ e₃ e₄ e₅ e₆ : ℝ}
    (h₁ : p₁ ≤ Real.exp e₁) (h₂ : p₂ ≤ Real.exp e₂) (h₃ : p₃ ≤ Real.exp e₃)
    (h₄ : p₄ ≤ Real.exp e₄) (h₅ : p₅ ≤ Real.exp e₅) (h₆ : p₆ ≤ Real.exp e₆)
    (h₂0 : 0 ≤ p₂) (h₃0 : 0 ≤ p₃) (h₄0 : 0 ≤ p₄) (h₅0 : 0 ≤ p₅) (h₆0 : 0 ≤ p₆) :
    p₁ * (p₂ * p₃ * p₄ * p₅ * p₆) ≤ Real.exp (e₁ + e₂ + e₃ + e₄ + e₅ + e₆) := by
  have h23 : p₂ * p₃ ≤ Real.exp e₂ * Real.exp e₃ :=
    mul_le_mul h₂ h₃ h₃0 (Real.exp_pos _).le
  have h234 : p₂ * p₃ * p₄ ≤ Real.exp e₂ * Real.exp e₃ * Real.exp e₄ :=
    mul_le_mul h23 h₄ h₄0 (by positivity)
  have h2345 : p₂ * p₃ * p₄ * p₅ ≤ Real.exp e₂ * Real.exp e₃ * Real.exp e₄ * Real.exp e₅ :=
    mul_le_mul h234 h₅ h₅0 (by positivity)
  have h23456 : p₂ * p₃ * p₄ * p₅ * p₆ ≤
      Real.exp e₂ * Real.exp e₃ * Real.exp e₄ * Real.exp e₅ * Real.exp e₆ :=
    mul_le_mul h2345 h₆ h₆0 (by positivity)
  have hall := mul_le_mul h₁ h23456 (by positivity) (Real.exp_pos _).le
  refine hall.trans (le_of_eq ?_)
  simp only [Real.exp_add]
  ring

/-- `2^n ≤ e^{3B}` when `n ≤ 3B`. -/
theorem classNum_two_pow_le_exp_three_mul {n : ℕ} {B : ℝ} (hn : (n : ℝ) ≤ 3 * B) :
    (2 : ℝ) ^ n ≤ Real.exp (3 * B) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) he1 n
    _ = Real.exp (n * 1) := (Real.exp_nat_mul 1 n).symm
    _ ≤ Real.exp (3 * B) := Real.exp_le_exp.2 (by linarith)

/-- `nJ ≤ 3CBL` when `n ≤ 3B` and `J ≤ CL`. -/
theorem classNum_nJ_le {n J : ℕ} {B C L : ℝ} (hB : 0 ≤ B) (hn : (n : ℝ) ≤ 3 * B)
    (hJ : (J : ℝ) ≤ C * L) : ((n * J : ℕ) : ℝ) ≤ 3 * C * B * L := by
  push_cast
  have := mul_le_mul hn hJ (Nat.cast_nonneg _) (by linarith)
  linarith

/-- `(2A)^N ≤ e^{X log(2A)}` when `N ≤ X`. -/
theorem classNum_twoA_pow_le {N : ℕ} {X : ℝ} (hN : (N : ℝ) ≤ X) :
    (2 * oaiA) ^ N ≤ Real.exp (X * Real.log (2 * oaiA)) := by
  rw [classNum_pow_eq_exp_mul_log (by linarith [one_le_oaiA])]
  exact Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right hN (Real.log_nonneg (by linarith [one_le_oaiA])))

/-- `log(N + 1) ≤ 3C + 2L` when `N ≤ 3CBL`, `L ≤ B` and `B ≥ 1`, `L = log B`. -/
theorem classNum_log_succ_le {N : ℕ} {B C : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hN : (N : ℝ) ≤ 3 * C * B * Real.log B) :
    Real.log ((N : ℝ) + 1) ≤ 3 * C + 2 * Real.log B := by
  have hB0 : 0 < B := by linarith
  have hL0 : 0 ≤ Real.log B := Real.log_nonneg hB
  have hLB : Real.log B ≤ B := by linarith [Real.log_le_sub_one_of_pos hB0]
  have hBL : B * Real.log B ≤ B ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hLB hB0.le
  have hle : (N : ℝ) + 1 ≤ (3 * C + 1) * B ^ 2 := by
    have h1 : 3 * C * (B * Real.log B) ≤ 3 * C * B ^ 2 :=
      mul_le_mul_of_nonneg_left hBL (by linarith)
    have h2 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB
    nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc Real.log ((N : ℝ) + 1) ≤ Real.log ((3 * C + 1) * B ^ 2) :=
        Real.log_le_log (by linarith) hle
    _ = Real.log (3 * C + 1) + 2 * Real.log B := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 3 * C + 2 * Real.log B := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 3 * C + 1)]

/-- `(N+1)^{1+N} ≤ e^{4C(3C+2)BL²}` when `N ≤ 3CBL`, `L = log B ≥ 1`. -/
theorem classNum_succ_pow_le {N m : ℕ} {B C : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hL : 1 ≤ Real.log B) (hN : (N : ℝ) ≤ 3 * C * B * Real.log B) (hm : (m : ℝ) = 1 + N) :
    ((N : ℝ) + 1) ^ m ≤ Real.exp (4 * C * (3 * C + 2) * (B * Real.log B ^ 2)) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [classNum_pow_eq_exp_mul_log (by linarith)]
  apply Real.exp_le_exp.2
  have hlog0 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlog := classNum_log_succ_le hC hB hN
  have hBL : 1 ≤ B * Real.log B := one_le_mul_of_one_le_of_one_le hB hL
  have hCBL : 1 ≤ C * (B * Real.log B) := one_le_mul_of_one_le_of_one_le hC hBL
  have hexp : (m : ℝ) ≤ 4 * C * B * Real.log B := by
    rw [hm]; nlinarith
  have hC0 : 0 ≤ C := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hL0 : 0 ≤ Real.log B := by linarith
  have h4 : 0 ≤ 4 * C * B * Real.log B := by positivity
  have h3 : 3 * C ≤ 3 * C * Real.log B := by nlinarith
  calc (m : ℝ) * Real.log ((N : ℝ) + 1)
      ≤ (4 * C * B * Real.log B) * (3 * C + 2 * Real.log B) :=
        mul_le_mul hexp hlog hlog0 (by positivity)
    _ ≤ (4 * C * B * Real.log B) * (3 * C * Real.log B + 2 * Real.log B) :=
        mul_le_mul_of_nonneg_left (by linarith) h4
    _ = 4 * C * (3 * C + 2) * (B * Real.log B ^ 2) := by ring

/-- `β(B) ≤ 12 log B` once `log B ≥ 1`. -/
theorem classNum_mertensBound_le_twelve {B : ℝ} (hL : 1 ≤ Real.log B) :
    mertensBound B ≤ 12 * Real.log B := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold mertensBound
  have : Real.log B / Real.log 2 ≤ 2 * Real.log B := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- `max(1,v)^N ≤ e^{36CBL²}` when `v ≤ 12L`, `N ≤ 3CBL`, `L ≥ 1`. -/
theorem classNum_max_pow_le {N : ℕ} {B C L v : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hv : v ≤ 12 * L) (hN : (N : ℝ) ≤ 3 * C * B * L) :
    (max 1 v) ^ N ≤ Real.exp (36 * C * (B * L ^ 2)) := by
  have hmax : max 1 v ≤ 12 * L := max_le (by linarith) hv
  have hmax0 : 0 < max 1 v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [classNum_pow_eq_exp_mul_log hmax0]
  apply Real.exp_le_exp.2
  have hl0 : 0 ≤ Real.log (max 1 v) := Real.log_nonneg (le_max_left _ _)
  have hl : Real.log (max 1 v) ≤ 12 * L := by
    linarith [Real.log_le_sub_one_of_pos hmax0]
  have h0 : 0 ≤ 3 * C * B * L := by
    have : 0 ≤ C := by linarith
    have : 0 ≤ B := by linarith
    have : 0 ≤ L := by linarith
    positivity
  calc (N : ℝ) * Real.log (max 1 v) ≤ (3 * C * B * L) * (12 * L) :=
        mul_le_mul hN hl hl0 h0
    _ = 36 * C * (B * L ^ 2) := by ring

/-- `(M + 2 + B)/P₀ ≤ e^{−B^{1−ε}/2}` when `M ≤ CBL`, `log(C+3) ≤ B^{1−ε}/4` and
`L ≤ B^{1−ε}/8`. -/
theorem classNum_ratio_le {B C M : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hM : M ≤ C * B * Real.log B) (hB3 : Real.log B ≤ B ^ (1 - oaiEps) / 8)
    (hB4 : 4 * Real.log (C + 3) ≤ B ^ (1 - oaiEps)) :
    (M + 2 + B) / oaiP0 B ≤ Real.exp (-(B ^ (1 - oaiEps) / 2)) := by
  have hB0 : 0 < B := by linarith
  have hLB : Real.log B ≤ B := by linarith [Real.log_le_sub_one_of_pos hB0]
  have hP0 : 0 < oaiP0 B := Real.exp_pos _
  have hnum : M + 2 + B ≤ (C + 3) * B ^ 2 := by
    have h1 : C * B * Real.log B ≤ C * B * B :=
      mul_le_mul_of_nonneg_left hLB (by positivity)
    have h2 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB
    have h3 : B ≤ B ^ 2 := by nlinarith
    nlinarith
  have hlog : Real.log ((C + 3) * B ^ 2) ≤ B ^ (1 - oaiEps) / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith
  have hexp : (C + 3) * B ^ 2 ≤ Real.exp (B ^ (1 - oaiEps) / 2) := by
    calc (C + 3) * B ^ 2 = Real.exp (Real.log ((C + 3) * B ^ 2)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (B ^ (1 - oaiEps) / 2) := Real.exp_le_exp.2 hlog
  rw [div_le_iff₀ hP0]
  unfold oaiP0
  rw [← Real.exp_add]
  calc M + 2 + B ≤ (C + 3) * B ^ 2 := hnum
    _ ≤ Real.exp (B ^ (1 - oaiEps) / 2) := hexp
    _ = Real.exp (-(B ^ (1 - oaiEps) / 2) + B ^ (1 - oaiEps)) := by congr 1; ring

/-- `β^K ≤ e^{−B^{1+ε}/2}` when `0 ≤ β ≤ e^{−B^{1−ε}/2}` and `K ≥ B^{2ε}`. -/
theorem classNum_ratio_pow_le {B β : ℝ} {K : ℕ} (hB : 0 < B) (hβ0 : 0 ≤ β)
    (hβ : β ≤ Real.exp (-(B ^ (1 - oaiEps) / 2))) (hK : B ^ (2 * oaiEps) ≤ K) :
    β ^ K ≤ Real.exp (-(B ^ (1 + oaiEps) / 2)) := by
  have hX0 : 0 ≤ B ^ (1 - oaiEps) := Real.rpow_nonneg hB.le _
  calc β ^ K ≤ Real.exp (-(B ^ (1 - oaiEps) / 2)) ^ K := pow_le_pow_left₀ hβ0 hβ K
    _ = Real.exp (K * (-(B ^ (1 - oaiEps) / 2))) := (Real.exp_nat_mul _ K).symm
    _ ≤ Real.exp (B ^ (2 * oaiEps) * (-(B ^ (1 - oaiEps) / 2))) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hK (by linarith))
    _ = Real.exp (-(B ^ (1 + oaiEps) / 2)) := by
        congr 1
        have : B ^ (1 + oaiEps) = B ^ (2 * oaiEps) * B ^ (1 - oaiEps) := by
          rw [← Real.rpow_add hB]; congr 1; ring
        rw [this]; ring

/-- The exponents: `3B + 3CBLa + 4C(3C+2)BL² + CBL² + 36CBL² − B^{1+ε}/2 ≤ −B^{1+ε/2}` once
`L ≥ 1`, `L² ≤ B^{ε/2}` and `B^{ε/2} ≥ 2(K₁ + 1)`. -/
theorem classNum_exponent_sum_le {B C L a : ℝ} (hC : 1 ≤ C) (ha : 0 ≤ a) (hB : 0 < B)
    (hL : 1 ≤ L) (hL2 : L ^ 2 ≤ B ^ (oaiEps / 2))
    (hB5 : 2 * ((3 + 3 * C * a + 4 * C * (3 * C + 2) + C + 36 * C) + 1) ≤ B ^ (oaiEps / 2)) :
    3 * B + 3 * C * B * L * a + 4 * C * (3 * C + 2) * (B * L ^ 2) + C * B * L ^ 2 +
        36 * C * (B * L ^ 2) + -(B ^ (1 + oaiEps) / 2) ≤ -B ^ (1 + oaiEps / 2) := by
  set K₁ : ℝ := 3 + 3 * C * a + 4 * C * (3 * C + 2) + C + 36 * C with hK₁_def
  set Y := B ^ (1 + oaiEps / 2) with hY_def
  have hC0 : 0 ≤ C := by linarith
  have hK₁ : 0 ≤ K₁ := by positivity
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hB.le _
  have hBL : B * L ≤ B * L ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hB.le; nlinarith
  have hBL2 : B ≤ B * L ^ 2 := by
    have : 1 ≤ L ^ 2 := by nlinarith
    nlinarith
  have hBY : B * L ^ 2 ≤ Y := by
    have : Y = B * B ^ (oaiEps / 2) := by
      rw [hY_def, Real.rpow_add hB, Real.rpow_one]
    rw [this]; exact mul_le_mul_of_nonneg_left hL2 hB.le
  have hsum : 3 * B + 3 * C * B * L * a + 4 * C * (3 * C + 2) * (B * L ^ 2) +
      C * B * L ^ 2 + 36 * C * (B * L ^ 2) ≤ K₁ * Y := by
    have h1 : 3 * C * a * (B * L) ≤ 3 * C * a * (B * L ^ 2) :=
      mul_le_mul_of_nonneg_left hBL (by positivity)
    have h2 : K₁ * (B * L ^ 2) ≤ K₁ * Y := mul_le_mul_of_nonneg_left hBY hK₁
    have h3 : K₁ * (B * L ^ 2) = 3 * (B * L ^ 2) + 3 * C * a * (B * L ^ 2) +
        4 * C * (3 * C + 2) * (B * L ^ 2) + C * (B * L ^ 2) + 36 * C * (B * L ^ 2) := by
      rw [hK₁_def]; ring
    nlinarith
  have hbig : 2 * (K₁ + 1) * Y ≤ B ^ (1 + oaiEps) := by
    have : B ^ (1 + oaiEps) = Y * B ^ (oaiEps / 2) := by
      rw [hY_def, ← Real.rpow_add hB]; congr 1; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hB5 hY0
    linarith
  linarith

/-- OAI Lemma 13.7, numerics: the bound of `sum_class_le` is at most `exp(−B^{1+ε/2})` once
`n ≤ 3B`, `J ≤ C log B`, `D_max ≤ exp(C B log² B)`, `K ≥ B^{2ε}` and `0 ≤ M ≤ C B log B`. -/
theorem class_bound_small (C : ℝ) (hC : 1 ≤ C) : ∀ᶠ B : ℝ in atTop, ∀ (n J Dmax K : ℕ) (M : ℝ),
    (n : ℝ) ≤ 3 * B → (J : ℝ) ≤ C * Real.log B →
    (Dmax : ℝ) ≤ Real.exp (C * B * Real.log B ^ 2) →
    B ^ (2 * oaiEps) ≤ K → 0 ≤ M → M ≤ C * B * Real.log B →
    2 ^ n * ((2 * oaiA) ^ (n * J) * (((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) * Dmax *
        (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ (n * J) * ((M + 2 + B) / oaiP0 B) ^ K) ≤
      Real.exp (-B ^ (1 + oaiEps / 2)) := by
  have hε0 : 0 < oaiEps := by unfold oaiEps; norm_num
  have hε1 : oaiEps < 1 := by unfold oaiEps; norm_num
  have ha : 0 ≤ Real.log (2 * oaiA) := Real.log_nonneg (by linarith [one_le_oaiA])
  -- the eventual conditions on `B`
  have hev1 : ∀ᶠ B : ℝ in atTop, Real.exp 1 ≤ B := eventually_ge_atTop _
  have hev2 : ∀ᶠ B : ℝ in atTop, Real.log B ≤ B ^ (oaiEps / 4) := by
    filter_upwards [(isLittleO_log_rpow_atTop (by positivity : 0 < oaiEps / 4)).def
      (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop (0 : ℝ)] with B hB hB0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg hB0 _)] at hB
    exact (le_abs_self _).trans hB
  have hev3 : ∀ᶠ B : ℝ in atTop, Real.log B ≤ B ^ (1 - oaiEps) / 8 := by
    filter_upwards [(isLittleO_log_rpow_atTop (by linarith : 0 < 1 - oaiEps)).def
      (by norm_num : (0 : ℝ) < 1 / 8), eventually_ge_atTop (0 : ℝ)] with B hB hB0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hB0 _)] at hB
    linarith [le_abs_self (Real.log B)]
  have hev4 : ∀ᶠ B : ℝ in atTop, 4 * Real.log (C + 3) ≤ B ^ (1 - oaiEps) :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - oaiEps)).eventually_ge_atTop _
  have hev5 : ∀ᶠ B : ℝ in atTop, 2 * ((3 + 3 * C * Real.log (2 * oaiA) +
      4 * C * (3 * C + 2) + C + 36 * C) + 1) ≤ B ^ (oaiEps / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < oaiEps / 2)).eventually_ge_atTop _
  filter_upwards [hev1, hev2, hev3, hev4, hev5] with B hB1 hB2 hB3 hB4 hB5
  intro n J Dmax K M hn hJ hD hK hM0 hM
  -- basic facts on `B` and `L = log B`
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hB0 : 0 < B := by linarith
  have hBone : 1 ≤ B := by linarith
  have hL1 : 1 ≤ Real.log B := by
    have := Real.log_le_log (Real.exp_pos 1) hB1
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ Real.log B := by linarith
  have hL2 : Real.log B ^ 2 ≤ B ^ (oaiEps / 2) := by
    have h := pow_le_pow_left₀ hL0 hB2 2
    have h' : (B ^ (oaiEps / 4)) ^ 2 = B ^ (oaiEps / 2) := by
      rw [sq, ← Real.rpow_add hB0]; congr 1; ring
    linarith
  have hN := classNum_nJ_le hB0.le hn hJ
  -- the six factors
  have hF1 := classNum_two_pow_le_exp_three_mul hn
  have hF2 := classNum_twoA_pow_le hN
  have hF3 := classNum_succ_pow_le (m := 1 + J * n) hC hBone hL1 hN (by push_cast; ring)
  have hv : ∑ q ∈ bandSet B, (q : ℝ)⁻¹ ≤ 12 * Real.log B := by
    have : ∑ q ∈ bandSet B, (q : ℝ)⁻¹ = bandMass B := by
      unfold bandMass; simp only [one_div]
    rw [this]
    exact (bandMass_le hBone).trans (classNum_mertensBound_le_twelve hL1)
  have hF5 := classNum_max_pow_le hC hBone hL1 hv hN
  have hβ0 : 0 ≤ (M + 2 + B) / oaiP0 B := div_nonneg (by linarith) (Real.exp_pos _).le
  have hF6 := classNum_ratio_pow_le hB0 hβ0 (classNum_ratio_le hC hBone hM hB3 hB4) hK
  -- nonnegativity of the factors
  have hP20 : (0 : ℝ) ≤ (2 * oaiA) ^ (n * J) := pow_nonneg (by linarith [one_le_oaiA]) _
  have hP30 : (0 : ℝ) ≤ (((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) :=
    pow_nonneg (by positivity) _
  have hP40 : (0 : ℝ) ≤ (Dmax : ℝ) := Nat.cast_nonneg _
  have hP50 : (0 : ℝ) ≤ (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ (n * J) :=
    pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hP60 : (0 : ℝ) ≤ ((M + 2 + B) / oaiP0 B) ^ K := pow_nonneg hβ0 _
  refine (classNum_mul_six_le_exp hF1 hF2 hF3 hD hF5 hF6 hP20 hP30 hP40 hP50 hP60).trans ?_
  exact Real.exp_le_exp.2 (classNum_exponent_sum_le hC ha hB0 hL1 hL2 hB5)

end

end GelfondSarnak.Morphic
