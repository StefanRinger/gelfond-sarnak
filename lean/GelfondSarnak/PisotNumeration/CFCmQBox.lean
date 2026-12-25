import GelfondSarnak.PisotNumeration.CFCmQDecomp
import GelfondSarnak.Arithmetic.TransferInterface

/-!
# The dyadic prime boxes of the prime-pair transfer

Paper, proof of Lemma `ccost:pair-transfer`: "Split the remaining two variables into dyadic
boxes … they satisfy the displayed restrictions. With `a_p = u(p) log p` and the middle-prime
restriction included, Cauchy–Schwarz in `y` bounds a box sum squared by … `≪_C (MY)² E_b(X)`."

The Cauchy–Schwarz step and the passage from the averaged pair correlations to the bilinear
bound are the statement `TypeIIEstimate` (`a:l2-bilinear`, produced from averaged pair
bounds by `cchar_typeII`). Here:

* `cfcmq_dyadic_sum`: `∑_{1 ≤ m < 2^J} f(m) = ∑_{i<J} ∑_{2^i ≤ m < 2^{i+1}} f(m)`;
* `cfcmq_main_eq_boxes`: the main bilinear term is the sum of the `J²` Type II box sums with the
  coefficients `α_p = [p ∈ 𝒫] u(p) log p` and `u(y)`;
* `cfcmq_box_le`: every box sum is at most `C² log(8X) √C_b · 2X E` (boxes violating the size
  restrictions are empty);
* `cfcmq_main_le`: `|main| ≤ J² C² log(8X) √C_b 2XE`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset Real ArithmeticFunction GelfondSarnak.Arithmetic

/-- `∑_{1 ≤ m < 2^J} f(m) = ∑_{i<J} ∑_{2^i ≤ m < 2·2^i} f(m)`. -/
theorem cfcmq_dyadic_sum (f : ℕ → ℂ) (J : ℕ) :
    ∑ m ∈ Ico 1 (2 ^ J), f m = ∑ i ∈ range J, ∑ m ∈ Ico (2 ^ i) (2 * 2 ^ i), f m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← ih, sum_Ico_consecutive f Nat.one_le_two_pow (by omega), pow_succ,
      mul_comm]

/-- The coefficient `α_p = [p ∈ 𝒫] log p · u(p)`. -/
def cfcmqAlpha (N A B : ℕ) (u : ℕ → ℂ) (p : ℕ) : ℂ :=
  if p ∈ cfcmqPs N A B then (Real.log p : ℂ) * u p else 0

/-- The main term as the sum of the `J²` dyadic Type II box sums. -/
theorem cfcmq_main_eq_boxes {X : ℝ} (I : SummationInterval X) (N A B J : ℕ) (hNJ : N < 2 ^ J)
    (hI : ∀ n ∈ I.indices, 1 ≤ n ∧ n ≤ N) (u F : ℕ → ℂ) :
    cfcmqMain I.indices N A B u F = ∑ i ∈ range J, ∑ j ∈ range J,
      typeIISum F I (2 ^ i) (2 ^ j) (cfcmqAlpha N A B u) u := by
  have hPsub : ∀ p ∈ cfcmqPs N A B, p ∈ Ico 1 (2 ^ J) := fun p hp => by
    have := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_Ico.mpr ⟨this.1, by omega⟩
  unfold cfcmqMain
  set T : ℕ → ℕ → ℂ := fun p y => cfcmqAlpha N A B u p * u y *
    (if p * y ∈ I.indices then F (p * y) else 0) with hT
  have h1 : ∑ p ∈ cfcmqPs N A B, ∑ y ∈ Icc 1 N,
      (Real.log p : ℂ) * (if p * y ∈ I.indices then u p * u y * F (p * y) else 0) =
      ∑ p ∈ Ico 1 (2 ^ J), ∑ y ∈ Ico 1 (2 ^ J), T p y := by
    calc _ = ∑ p ∈ cfcmqPs N A B, ∑ y ∈ Icc 1 N, T p y := by
          refine sum_congr rfl fun p hp => sum_congr rfl fun y _ => ?_
          simp only [hT, cfcmqAlpha, hp, ite_true]
          split_ifs <;> ring
      _ = ∑ p ∈ cfcmqPs N A B, ∑ y ∈ Ico 1 (2 ^ J), T p y := by
          refine sum_congr rfl fun p hp => ?_
          have hp1 : 1 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
          refine sum_subset (fun y hy => ?_) (fun y hy2 hy => ?_)
          · have := mem_Icc.mp hy; exact mem_Ico.mpr ⟨this.1, by omega⟩
          · have hy1 : 1 ≤ y := (mem_Ico.mp hy2).1
            have hyN : ¬ y ≤ N := fun h => hy (mem_Icc.mpr ⟨hy1, h⟩)
            have : p * y ∉ I.indices := fun hmem => by
              have := (hI _ hmem).2
              have : y ≤ p * y := Nat.le_mul_of_pos_left y hp1
              omega
            simp [hT, this]
      _ = _ := by
          refine sum_subset hPsub (fun p _ hp => sum_eq_zero fun y _ => ?_)
          simp [hT, cfcmqAlpha, hp]
  rw [h1, cfcmq_dyadic_sum _ J]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun p _ => cfcmq_dyadic_sum (T p) J, sum_comm]
  rfl

/-- Scaling the first coefficient of a Type II box sum. -/
theorem cfcmq_typeIISum_smul {X : ℝ} (F : ℕ → ℂ) (I : SummationInterval X) (M Y : ℕ)
    (a b : ℕ → ℂ) (c : ℂ) :
    typeIISum F I M Y (fun m => c * a m) b = c * typeIISum F I M Y a b := by
  unfold typeIISum
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  ring

/-- `|α_p| ≤ C log(2M)` on `[M, 2M)`. -/
theorem cfcmq_alpha_norm_le (N A B : ℕ) {u : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (huC : ∀ n, ‖u n‖ ≤ C)
    {M m : ℕ} (hm : m ∈ Ico M (2 * M)) :
    ‖cfcmqAlpha N A B u m‖ ≤ C * Real.log (2 * M) := by
  unfold cfcmqAlpha
  split_ifs with hp
  · have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hp).1).1
    have hm2 : (m : ℝ) ≤ 2 * M := by
      have := (mem_Ico.mp hm).2; exact_mod_cast this.le
    have hlog : Real.log m ≤ Real.log (2 * M) := Real.log_le_log (by exact_mod_cast hm1) hm2
    have hlog0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0, mul_comm]
    exact mul_le_mul (huC m) hlog hlog0 hC
  · rw [norm_zero]
    have hM : 1 ≤ M := by have := mem_Ico.mp hm; omega
    have : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith)
    positivity

/-- Paper, proof of `ccost:pair-transfer` (one dyadic box): the Type II box sum with the
middle-prime coefficients is at most `C² log(8X) √C_b · 2X · E`. Boxes that violate the size
restrictions `M, Y > X^b/2`, `X/4 < MY < 2X` contain no middle prime `p` with `py ∈ I`. -/
theorem cfcmq_box_le {X b E Cb C : ℝ} (hX : 2 ≤ X) (hb0 : 0 < b) (hb1 : b < 1) (hC : 1 ≤ C)
    (hE : 0 ≤ E) (I : SummationInterval X) {u F : ℕ → ℂ} (huC : ∀ n, ‖u n‖ ≤ C)
    (hII : TypeIIEstimate X (X ^ b) E Cb F) (M Y : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Y) :
    ‖typeIISum F I M Y (cfcmqAlpha ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ u) u‖ ≤
      C ^ 2 * Real.log (8 * X) * √Cb * (2 * X) * E := by
  have hX0 : 0 < X := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hlog8 : 0 ≤ Real.log (8 * X) := Real.log_nonneg (by linarith)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  set α := cfcmqAlpha ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ u with hα
  by_cases hcond : X ^ b / 2 < (M : ℝ) ∧ X ^ b / 2 < (Y : ℝ) ∧ X / 4 < (M : ℝ) * Y ∧
      (M : ℝ) * Y < 2 * X
  · obtain ⟨h1, h2, h3, h4⟩ := hcond
    have hlog2M : 0 < Real.log (2 * M) := Real.log_pos (by linarith)
    set c : ℝ := C * Real.log (2 * M) with hc
    have hc0 : 0 < c := mul_pos (by linarith) hlog2M
    set a : ℕ → ℂ := fun m => (c : ℂ)⁻¹ * α m with ha
    have hαa : α = fun m => (c : ℂ) * a m := by
      have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
      funext m; rw [ha]; dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc', one_mul]
    have hab : ∀ m ∈ Ico M (2 * M), ‖a m‖ ≤ 1 := by
      intro m hm
      rw [ha, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
      rw [inv_mul_le_iff₀ hc0, mul_one]
      exact cfcmq_alpha_norm_le _ _ _ hC0 huC hm
    have hbound := hII I M Y hM hY h1 h2 h3 h4 a u hab
    have hu2 : √(∑ n ∈ Ico Y (2 * Y), ‖u n‖ ^ 2) ≤ C * √(Y : ℝ) := by
      have hs : ∑ n ∈ Ico Y (2 * Y), ‖u n‖ ^ 2 ≤ C ^ 2 * Y := by
        calc ∑ n ∈ Ico Y (2 * Y), ‖u n‖ ^ 2 ≤ ∑ _n ∈ Ico Y (2 * Y), C ^ 2 :=
              sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (huC n) 2
          _ = C ^ 2 * Y := by
              rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
              congr 1; push_cast [show 2 * Y - Y = Y by omega]; ring
      calc √(∑ n ∈ Ico Y (2 * Y), ‖u n‖ ^ 2) ≤ √(C ^ 2 * Y) := Real.sqrt_le_sqrt hs
        _ = C * √(Y : ℝ) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC0]
    have hYY : √(Y : ℝ) * √(Y : ℝ) = Y := Real.mul_self_sqrt (by positivity)
    have hlogM : Real.log (2 * M) ≤ Real.log (8 * X) := by
      refine Real.log_le_log (by linarith) ?_
      have : (M : ℝ) ≤ M * Y := le_mul_of_one_le_right (by positivity) hYr
      linarith
    rw [hαa, cfcmq_typeIISum_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc0]
    have hsC : 0 ≤ √Cb := Real.sqrt_nonneg _
    calc c * ‖typeIISum F I M Y a u‖
        ≤ c * (√Cb * M * √(Y : ℝ) * E * (C * √(Y : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (hbound.trans ?_) hc0.le
          exact mul_le_mul_of_nonneg_left hu2 (by positivity)
      _ = C ^ 2 * Real.log (2 * M) * √Cb * ((M : ℝ) * (√(Y : ℝ) * √(Y : ℝ))) * E := by
          rw [hc]; ring
      _ ≤ C ^ 2 * Real.log (8 * X) * √Cb * (2 * X) * E := by
          rw [hYY]
          gcongr
  · have hzero : typeIISum F I M Y α u = 0 := by
      unfold typeIISum
      refine sum_eq_zero fun m hm => sum_eq_zero fun y hy => ?_
      by_cases hp : m ∈ cfcmqPs ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊
      · by_cases hmy : m * y ∈ I.indices
        · exfalso
          apply hcond
          have hp' := (mem_filter.mp hp).2
          have hA : X ^ b < (m : ℝ) := Nat.lt_of_floor_lt hp'.2.1
          have hB : (m : ℝ) ≤ X ^ (1 - b) :=
            (Nat.le_floor_iff (Real.rpow_nonneg hX0.le _)).mp hp'.2.2
          have hlow : X ≤ (m : ℝ) * y := by exact_mod_cast I.lower _ hmy
          have hup : (m : ℝ) * y < 2 * X := by exact_mod_cast I.upper _ hmy
          have hm' := mem_Ico.mp hm
          have hy' := mem_Ico.mp hy
          have hm1 : (M : ℝ) ≤ m := by exact_mod_cast hm'.1
          have hm2 : (m : ℝ) < 2 * M := by exact_mod_cast hm'.2
          have hy1 : (Y : ℝ) ≤ y := by exact_mod_cast hy'.1
          have hy2 : (y : ℝ) < 2 * Y := by exact_mod_cast hy'.2
          have hsplit : X ^ b * X ^ (1 - b) = X := by
            rw [← Real.rpow_add hX0]; simp
          have hXb : 0 < X ^ b := Real.rpow_pos_of_pos hX0 _
          have hm0 : (0 : ℝ) < m := by linarith
          have hyb : X ^ b ≤ (y : ℝ) := by
            by_contra hcon
            push Not at hcon
            have : (m : ℝ) * y < X ^ (1 - b) * X ^ b := by
              calc (m : ℝ) * y < m * X ^ b := mul_lt_mul_of_pos_left hcon hm0
                _ ≤ X ^ (1 - b) * X ^ b := mul_le_mul_of_nonneg_right hB hXb.le
            nlinarith
          refine ⟨by linarith, by linarith, ?_, ?_⟩
          · nlinarith
          · nlinarith
        · simp [hmy]
      · simp [hα, cfcmqAlpha, hp]
    rw [hzero, norm_zero]
    positivity

/-- The indices of a summation interval at scale `X ≥ 1` lie in `[1, ⌊2X⌋]`. -/
theorem cfcmq_interval_range {X : ℝ} (hX : 1 ≤ X) (I : SummationInterval X) :
    ∀ n ∈ I.indices, 1 ≤ n ∧ n ≤ ⌊2 * X⌋₊ := fun _ hn =>
  mem_Icc.mp (I.mem_factor_range hX hn)

/-- Paper, proof of `ccost:pair-transfer` (the sum over the dyadic boxes):
`|main| ≤ J² · C² log(8X) √C_b · 2X · E` with `J = log₂⌊2X⌋ + 1`. -/
theorem cfcmq_main_le {X b E Cb C : ℝ} (hX : 2 ≤ X) (hb0 : 0 < b) (hb1 : b < 1) (hC : 1 ≤ C)
    (hE : 0 ≤ E) (I : SummationInterval X) {u F : ℕ → ℂ} (huC : ∀ n, ‖u n‖ ≤ C)
    (hII : TypeIIEstimate X (X ^ b) E Cb F) :
    ‖cfcmqMain I.indices ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ u F‖ ≤
      ((Nat.log 2 ⌊2 * X⌋₊ + 1 : ℕ) : ℝ) ^ 2 * (C ^ 2 * Real.log (8 * X) * √Cb * (2 * X) * E) := by
  set J := Nat.log 2 ⌊2 * X⌋₊ + 1 with hJ
  have hNJ : ⌊2 * X⌋₊ < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [cfcmq_main_eq_boxes I _ _ _ J hNJ (cfcmq_interval_range (by linarith) I) u F]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range J, ‖∑ j ∈ range J, typeIISum F I (2 ^ i) (2 ^ j)
        (cfcmqAlpha ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ u) u‖
      ≤ ∑ _i ∈ range J, ∑ _j ∈ range J, C ^ 2 * Real.log (8 * X) * √Cb * (2 * X) * E :=
        sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
          cfcmq_box_le hX hb0 hb1 hC hE I huC hII _ _ Nat.one_le_two_pow Nat.one_le_two_pow)
    _ = _ := by rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring

end GelfondSarnak.PisotNumeration
