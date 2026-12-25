import GelfondSarnak.PisotNumeration.CFCmQBox

/-!
# The prime-pair transfer (Paper, Lemma `ccost:pair-transfer`)

Let `|F| ≤ 1`, `u` bounded by `C ≥ 1` with `u(py) = u(p)u(y)` for primes `p ∤ y` (in particular
every `u` multiplicative on coprime arguments), `0 < b ≤ 1/4`, `X ≥ 2`, `I ⊂ [X, 2X)` an
interval, and suppose the Type II estimate at scale `X` with `U = X^b` (all boxes
`M, Y > X^b/2`, `X/4 < MY < 2X`, coefficients `|a_m| ≤ 1`):
`|∑_{m,n} a_m b_n F(mn)[mn ∈ I]| ≤ √C_b M √Y E ‖b‖₂` (`TypeIIEstimate X (X^b) E C_b F`; this is
what the averaged pair-correlation bounds give by `a:l2-bilinear`, cf. `cchar_typeII`). Then

`|∑_{n∈I} u(n)F(n)| log X ≤ C² X (50 + 25 b log X + 25 log(2X) X^{-b/2}) + 20 C² √C_b E X log³(8X)`

(`cfcmq_pair_transfer`). Divided by `X log X` this is the paper's
`≪_C b + (log X)^{-1} + √E_b(X)` (with `E_b ≍ C_b E²`), up to the harmless factor `log²(8X)`
in front of `√E_b`, which is a power saving here.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset Real ArithmeticFunction GelfondSarnak.Arithmetic

/-- `log₂⌊2X⌋ + 1 ≤ 3 log(2X)` for `X ≥ 2`. -/
theorem cfcmq_J_le {X : ℝ} (hX : 2 ≤ X) :
    ((Nat.log 2 ⌊2 * X⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 * X) := by
  set N := ⌊2 * X⌋₊ with hN
  have hN4 : 4 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hNX : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have hl2 := Real.log_two_gt_d9
  have hlN : Real.log 4 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN4)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlNX : Real.log N ≤ Real.log (2 * X) := Real.log_le_log hN0 hNX
  have hk0 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl2.le hk0]

/-- The prime-power part `8 log(2X) X^{-b/2}`, from `cfcmq_nonprime_div_le`. -/
theorem cfcmq_S3_le {X b : ℝ} (hX : 2 ≤ X) (hb0 : 0 < b) (hb1 : b ≤ 1 / 4) :
    ∑ d ∈ Ioc ⌊X ^ b⌋₊ ⌊2 * X⌋₊, (if d.Prime then 0 else Λ d) / d ≤
      8 * Real.log (2 * X) * X ^ (-(b / 2)) := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set A := ⌊X ^ b⌋₊ with hA
  set N := ⌊2 * X⌋₊ with hN
  have hXb1 : 1 ≤ X ^ b := Real.one_le_rpow hX1 hb0.le
  have hXbX : X ^ b ≤ X := by
    calc X ^ b ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hA1 : 1 ≤ A := Nat.le_floor (by push_cast; linarith)
  have hAX : (A : ℝ) ≤ X ^ b := Nat.floor_le (by linarith)
  have hAlow : X ^ b < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNlow : X ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one (2 * X); linarith
  have hAN : A ≤ N := by
    have : (A : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNX : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hmain := cfcmq_nonprime_div_le A N hA1 hAN
  refine hmain.trans ?_
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : Real.log N ≤ Real.log (2 * X) := Real.log_le_log hN0 hNX
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  set t := X ^ (-(b / 2)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hX0 _
  have hXb2 : X ^ (b / 2) * t = 1 := by
    rw [ht, ← Real.rpow_add hX0]; simp
  have hXb2' : X ^ (b / 2) * X ^ (b / 2) = X ^ b := by
    rw [← Real.rpow_add hX0]; ring_nf
  have hXb20 : 0 < X ^ (b / 2) := Real.rpow_pos_of_pos hX0 _
  -- `1/√N ≤ t`
  have h1 : 1 / √(N : ℝ) ≤ t := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hN0)]
    have hsq : X ^ (b / 2) ≤ √(N : ℝ) := by
      rw [Real.le_sqrt (by positivity) hN0.le, sq, hXb2']
      linarith
    nlinarith
  -- `2/√A ≤ 3 t`
  have h2 : 2 / √(A : ℝ) ≤ 3 * t := by
    have hA0 : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
    have hsA := Real.sqrt_pos.mpr hA0
    rw [div_le_iff₀ hsA]
    have hsAA : √(A : ℝ) * √(A : ℝ) = A := Real.mul_self_sqrt hA0.le
    have hkey : 2 * X ^ (b / 2) ≤ 3 * √(A : ℝ) := by
      have : (2 * X ^ (b / 2)) ^ 2 ≤ (3 * √(A : ℝ)) ^ 2 := by
        have hA1r : (1 : ℝ) ≤ A := by exact_mod_cast hA1
        have h2A : X ^ b ≤ 2 * A := by linarith
        nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this
    nlinarith
  calc 2 * Real.log N * (1 / √(N : ℝ) + 2 / √(A : ℝ)) ≤ 2 * Real.log (2 * X) * (t + 3 * t) :=
        mul_le_mul (by linarith) (add_le_add h1 h2) (by positivity)
          (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith); positivity)
    _ = 8 * Real.log (2 * X) * t := by ring

/-- The small and large divisors: `∑_{d≤A} Λ(d)/d + ∑_{B<d≤N} Λ(d)/d ≤ 2K(2 + b log X)` with
`A = ⌊X^b⌋`, `B = ⌊X^{1−b}⌋`, `N = ⌊2X⌋` (here `log 2 + log 3 ≤ 2`). -/
theorem cfcmq_S12_le {X b : ℝ} (hX : 2 ≤ X) (hb0 : 0 < b) (hb1 : b ≤ 1 / 4) :
    ∑ d ∈ Ioc 0 ⌊X ^ b⌋₊, Λ d / d + ∑ d ∈ Ioc ⌊X ^ (1 - b)⌋₊ ⌊2 * X⌋₊, Λ d / d ≤
      cfcmqK * (4 + 2 * b * Real.log X) := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set A := ⌊X ^ b⌋₊ with hA
  set B := ⌊X ^ (1 - b)⌋₊ with hB
  set N := ⌊2 * X⌋₊ with hN
  have hXb1 : 1 ≤ X ^ b := Real.one_le_rpow hX1 hb0.le
  have hXb0 : 0 < X ^ b := by linarith
  have hAX : (A : ℝ) ≤ X ^ b := Nat.floor_le (by linarith)
  have hXB : X ^ (1 - b) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBX : (B : ℝ) ≤ X ^ (1 - b) := Nat.floor_le (Real.rpow_nonneg hX0.le _)
  have hX1b : X ^ (1 - b) ≤ X := by
    calc X ^ (1 - b) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hNX : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hNlow : X ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one (2 * X); linarith
  have hBN : B ≤ N := by
    have : (B : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hK := cfcmqK_pos
  have hl2 := Real.log_two_lt_d9
  have hl3 := Real.log_three_lt_d9
  have hlogXb : Real.log (X ^ b) = b * Real.log X := Real.log_rpow hX0 b
  -- small `d`
  have h1 := cfcmq_vonMangoldt_div_le 0 A (Nat.zero_le _)
  have hA1 : Real.log (((A : ℝ) + 1) / ((0 : ℕ) + 1)) ≤ Real.log 2 + b * Real.log X := by
    simp only [Nat.cast_zero, zero_add, div_one]
    rw [← hlogXb, ← Real.log_mul (by norm_num) hXb0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  -- large `d`
  have h2 := cfcmq_vonMangoldt_div_le B N hBN
  have hB1 : Real.log (((N : ℝ) + 1) / ((B : ℝ) + 1)) ≤ Real.log 3 + b * Real.log X := by
    rw [← hlogXb, ← Real.log_mul (by norm_num) hXb0.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    have hsplit : X ^ b * X ^ (1 - b) = X := by rw [← Real.rpow_add hX0]; simp
    have : 3 * X ^ b * X ^ (1 - b) ≤ 3 * X ^ b * ((B : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hXB.le (by positivity)
    nlinarith
  calc _ ≤ cfcmqK * (1 + Real.log (((A : ℝ) + 1) / ((0 : ℕ) + 1))) +
        cfcmqK * (1 + Real.log (((N : ℝ) + 1) / ((B : ℝ) + 1))) := add_le_add h1 h2
    _ ≤ cfcmqK * (1 + (Real.log 2 + b * Real.log X)) +
        cfcmqK * (1 + (Real.log 3 + b * Real.log X)) := by gcongr
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 1000000 in
/-- Paper, Lemma `ccost:pair-transfer` (Prime-pair transfer without a logarithmic loss), in
explicit form at one dyadic scale. For `X ≥ 2`, `0 < b ≤ 1/4`, `C ≥ 1`, `u` bounded by `C`
with `u(py) = u(p)u(y)` for primes `p ∤ y`, `|F| ≤ 1`, an interval `I ⊂ [X, 2X)` and the Type II
estimate at scale `X` with `U = X^b`:
`|∑_{n∈I} u(n)F(n)| log X ≤ C² X (50 + 25 b log X + 25 log(2X) X^{-b/2})
  + 20 C² √C_b E X log³(8X)`. -/
theorem cfcmq_pair_transfer {X b E Cb C : ℝ} (hX : 2 ≤ X) (hb0 : 0 < b) (hb1 : b ≤ 1 / 4)
    (hC : 1 ≤ C) (hE : 0 ≤ E) (I : SummationInterval X) {u F : ℕ → ℂ}
    (huC : ∀ n, ‖u n‖ ≤ C) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hu : ∀ p y : ℕ, p.Prime → 0 < y → ¬ p ∣ y → u (p * y) = u p * u y)
    (hII : TypeIIEstimate X (X ^ b) E Cb F) :
    ‖∑ n ∈ I.indices, u n * F n‖ * Real.log X ≤
      C ^ 2 * X * (50 + 25 * b * Real.log X + 25 * Real.log (2 * X) * X ^ (-(b / 2))) +
        20 * C ^ 2 * √Cb * E * X * Real.log (8 * X) ^ 3 := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hCC : C ≤ C ^ 2 := by nlinarith
  set A := ⌊X ^ b⌋₊ with hA
  set B := ⌊X ^ (1 - b)⌋₊ with hB
  set N := ⌊2 * X⌋₊ with hN
  have hNX : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hN0 : (0 : ℝ) < N := by
    have := Nat.lt_floor_add_one (2 * X)
    have h4 : 4 ≤ N := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast (show 0 < N by omega)
  have hI := cfcmq_interval_range hX1 I
  have hlog2X : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hlog8X : Real.log (2 * X) ≤ Real.log (8 * X) := Real.log_le_log (by linarith) (by linarith)
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlogN : Real.log N ≤ Real.log (2 * X) := Real.log_le_log hN0 hNX
  set t := X ^ (-(b / 2)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hX0 _
  -- the first step: `log X` against `log n`
  have hsplit : (Real.log X : ℂ) * ∑ n ∈ I.indices, u n * F n =
      ∑ n ∈ I.indices, (Real.log n : ℂ) * (u n * F n) +
        ∑ n ∈ I.indices, ((Real.log X : ℂ) - Real.log n) * (u n * F n) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have hfirst : ‖∑ n ∈ I.indices, ((Real.log X : ℂ) - Real.log n) * (u n * F n)‖ ≤
      2 * Real.log 2 * C * X := by
    refine (norm_sum_le _ _).trans ?_
    have hcard : ((I.indices.card : ℕ) : ℝ) ≤ 2 * X := by
      have : I.indices ⊆ Icc 1 N := fun n hn => mem_Icc.mpr (hI n hn)
      have h := card_le_card this
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      exact (Nat.cast_le.mpr h).trans hNX
    calc ∑ n ∈ I.indices, ‖((Real.log X : ℂ) - Real.log n) * (u n * F n)‖
        ≤ ∑ _n ∈ I.indices, Real.log 2 * C := by
          refine sum_le_sum fun n hn => ?_
          have hlow := I.lower n hn
          have hup := I.upper n hn
          have hn0 : (0 : ℝ) < n := by linarith
          have h1 : Real.log X ≤ Real.log n := Real.log_le_log hX0 hlow
          have h2 : Real.log n ≤ Real.log 2 + Real.log X := by
            rw [← Real.log_mul (by norm_num) hX0.ne']
            exact Real.log_le_log hn0 hup.le
          rw [norm_mul, norm_mul]
          have h3 : ‖((Real.log X : ℂ) - Real.log n)‖ ≤ Real.log 2 := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
              abs_of_nonneg (by linarith)]
            linarith
          have h4 : ‖u n‖ * ‖F n‖ ≤ C := by
            calc ‖u n‖ * ‖F n‖ ≤ C * 1 := mul_le_mul (huC n) (hF n) (norm_nonneg _) hC0
              _ = C := mul_one C
          exact mul_le_mul h3 h4 (by positivity) (Real.log_nonneg (by norm_num))
      _ = (I.indices.card : ℝ) * (Real.log 2 * C) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * X * (Real.log 2 * C) := by
          have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  -- the decomposition and the boxes
  have hdec := cfcmq_decomp I.indices N A B hI u F hC huC hF hu
  have hmain := cfcmq_main_le hX hb0 (by linarith) hC hE I huC hII
  have hS12 := cfcmq_S12_le hX hb0 hb1
  have hS3 := cfcmq_S3_le hX hb0 hb1
  have hJ := cfcmq_J_le hX
  -- the discrepancy constant
  have hXb1 : 1 ≤ X ^ b := Real.one_le_rpow hX1 hb0.le
  have hAlow : X ^ b < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdisc : 2 * C ^ 2 * N * Real.log N * (2 / ((A : ℝ) + 1)) ≤
      8 * C ^ 2 * X * Real.log (2 * X) * t := by
    have hXbt : X ^ (-b) ≤ t := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hinv : 2 / ((A : ℝ) + 1) ≤ 2 * X ^ (-b) := by
      rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
      have : 0 < X ^ b := by linarith
      rw [mul_assoc, inv_mul_eq_div, le_mul_iff_one_le_right (by norm_num), one_le_div this]
      linarith
    have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by
      have h4 : 4 ≤ N := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast (show 1 ≤ N by omega))
    calc 2 * C ^ 2 * N * Real.log N * (2 / ((A : ℝ) + 1))
        ≤ 2 * C ^ 2 * (2 * X) * Real.log (2 * X) * (2 * t) := by
          gcongr
          exact hinv.trans (by linarith)
      _ = _ := by ring
  -- the main term
  have hmain' : ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 *
      (C ^ 2 * Real.log (8 * X) * √Cb * (2 * X) * E) ≤
      20 * C ^ 2 * √Cb * E * X * Real.log (8 * X) ^ 3 := by
    have hJ2 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * Real.log (8 * X) ^ 2 := by
      have h0 : (0 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have := hJ.trans (mul_le_mul_of_nonneg_left hlog8X (by norm_num))
      nlinarith
    have hpos : 0 ≤ C ^ 2 * Real.log (8 * X) * √Cb * (2 * X) * E := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 8 * X by linarith); positivity
    calc _ ≤ 9 * Real.log (8 * X) ^ 2 * (C ^ 2 * Real.log (8 * X) * √Cb * (2 * X) * E) :=
          mul_le_mul_of_nonneg_right hJ2 hpos
      _ = 18 * C ^ 2 * √Cb * E * X * Real.log (8 * X) ^ 3 := by ring
      _ ≤ _ := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 8 * X by linarith)
          have : 0 ≤ C ^ 2 * √Cb * E * X * Real.log (8 * X) ^ 3 := by positivity
          nlinarith
  -- assembly
  have hK := cfcmqK_le
  have hK0 := cfcmqK_pos
  have hl2 := Real.log_two_lt_d9
  have hSsum : ∑ d ∈ Ioc 0 A, Λ d / d + ∑ d ∈ Ioc B N, Λ d / d +
      ∑ d ∈ Ioc A N, (if d.Prime then 0 else Λ d) / d ≤
      cfcmqK * (4 + 2 * b * Real.log X) + 8 * Real.log (2 * X) * t := add_le_add hS12 hS3
  have hbadterm : C * N * (∑ d ∈ Ioc 0 A, Λ d / d + ∑ d ∈ Ioc B N, Λ d / d +
      ∑ d ∈ Ioc A N, (if d.Prime then 0 else Λ d) / d) ≤
      C ^ 2 * (2 * X) * (22 + 11 * b * Real.log X + 8 * Real.log (2 * X) * t) := by
    have hb' : cfcmqK * (4 + 2 * b * Real.log X) ≤ 22 + 11 * b * Real.log X := by
      have : 0 ≤ b * Real.log X := by positivity
      nlinarith
    calc C * N * _ ≤ C ^ 2 * (2 * X) *
          (cfcmqK * (4 + 2 * b * Real.log X) + 8 * Real.log (2 * X) * t) := by
          refine mul_le_mul (mul_le_mul hCC hNX (Nat.cast_nonneg _) (by positivity)) hSsum
            ?_ (by positivity)
          refine add_nonneg (add_nonneg ?_ ?_) ?_ <;>
            refine sum_nonneg fun d _ => div_nonneg ?_ (Nat.cast_nonneg _)
          · exact vonMangoldt_nonneg
          · exact vonMangoldt_nonneg
          · split_ifs; exacts [le_rfl, vonMangoldt_nonneg]
      _ ≤ _ := by gcongr
  have htotal : ‖∑ n ∈ I.indices, (Real.log n : ℂ) * (u n * F n)‖ ≤
      C ^ 2 * (2 * X) * (22 + 11 * b * Real.log X + 8 * Real.log (2 * X) * t) +
        8 * C ^ 2 * X * Real.log (2 * X) * t +
        20 * C ^ 2 * √Cb * E * X * Real.log (8 * X) ^ 3 := by
    have h := norm_sub_norm_le (∑ n ∈ I.indices, (Real.log n : ℂ) * (u n * F n))
      (cfcmqMain I.indices N A B u F)
    linarith [hmain.trans hmain']
  have hlhs : ‖∑ n ∈ I.indices, u n * F n‖ * Real.log X =
      ‖(Real.log X : ℂ) * ∑ n ∈ I.indices, u n * F n‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogX0, mul_comm]
  rw [hlhs, hsplit]
  refine (norm_add_le _ _).trans ?_
  have hl2' : 2 * Real.log 2 * C * X ≤ 2 * C ^ 2 * X := by
    have : 2 * Real.log 2 * C * X ≤ 2 * 1 * C * X := by gcongr; linarith
    nlinarith
  have : 0 ≤ C ^ 2 * X * (b * Real.log X) := by positivity
  have : 0 ≤ C ^ 2 * X * (Real.log (2 * X) * t) := by positivity
  nlinarith [htotal, hfirst]

end GelfondSarnak.PisotNumeration
