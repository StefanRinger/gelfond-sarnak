import GelfondSarnak.Morphic.MinorExplicit
import GelfondSarnak.Morphic.ShortProjectedArcs

/-!
# Proof of `MinorShort` (display (d:minor-short)) from the prime count

Paper, proof of Lemma d:short-projected, display (d:minor-short). The parameters
are chosen as `L = log H`, `W = L^{1/10}`, `j₀ = ⌈√L⌉`, `j₁ = ⌊L/16⌋`,
`Q = ⌊√H⌋`; for `L ≥ 9^{10}` each of the five terms is `≪ L^{−1/60} = W^{−1/6}` except
`(∏p + H)/Y`, which is `≤ ε` for `Y ≥ Y₀`. For `L < 9^{10}` the trivial bound `1` suffices.
The constant is `C = 4000`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MorphicInputs

theorem sqrt_ge_of_le (L : ℝ) (hL : (9 : ℝ) ^ 10 ≤ L) : (9 : ℝ) ^ 5 ≤ Real.sqrt L := by
  rw [show (9 : ℝ) ^ 5 = Real.sqrt ((9 ^ 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num at hL ⊢; linarith)

/-- `n^8 ≤ 2^n` for `n ≥ 576`. -/
theorem pow_eight_le_two_pow (n : ℕ) (hn : 576 ≤ n) : (n : ℝ) ^ 8 ≤ 2 ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : (24 : ℝ) ≤ Real.sqrt n := by
    rw [show (24 : ℝ) = Real.sqrt (24 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hn)
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hlog : Real.log n = 2 * Real.log (Real.sqrt n) := by
    conv_lhs => rw [← hsn]
    rw [Real.log_mul (by positivity) (by positivity)]; ring
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn0)
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h2 : 16 * Real.sqrt n ≤ n * Real.log 2 := by
    have h3 : 24 * 0.69 ≤ Real.sqrt n * Real.log 2 :=
      mul_le_mul hs hl2.le (by norm_num) (Real.sqrt_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (n : ℝ))
    have h5 : Real.sqrt n * (Real.sqrt n * Real.log 2) = n * Real.log 2 := by
      rw [← mul_assoc, hsn]
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith

theorem params_T1 (L : ℝ) (hL : (9 : ℝ) ^ 10 ≤ L) :
    Real.exp (-((Real.log ((⌊L / 16⌋₊ : ℝ) + 1) - 1 - Real.log (⌈Real.sqrt L⌉₊ : ℝ)) / 8)) ≤
      3 * L ^ (-(1 / 60 : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hs := sqrt_ge_of_le L hL
  have hj₁ : L / 16 ≤ (⌊L / 16⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hj₀ : (⌈Real.sqrt L⌉₊ : ℝ) ≤ 2 * Real.sqrt L := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg L); linarith
  have hj₀pos : (0 : ℝ) < ⌈Real.sqrt L⌉₊ := by
    have := Nat.le_ceil (Real.sqrt L); linarith
  have hl1 : Real.log L - 4 * Real.log 2 ≤ Real.log ((⌊L / 16⌋₊ : ℝ) + 1) := by
    have h := Real.log_le_log (by positivity) hj₁
    rw [Real.log_div hL0.ne' (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num,
      Real.log_pow] at h
    push_cast at h; linarith
  have hl2 : Real.log (⌈Real.sqrt L⌉₊ : ℝ) ≤ Real.log 2 + Real.log L / 2 := by
    have h := Real.log_le_log hj₀pos hj₀
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt hL0.le] at h
    exact h
  have hlog2 := Real.log_two_lt_d9
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hexp : -((Real.log ((⌊L / 16⌋₊ : ℝ) + 1) - 1 - Real.log (⌈Real.sqrt L⌉₊ : ℝ)) / 8) ≤
      1 + Real.log L * (-(1 / 60 : ℝ)) := by
    linarith
  calc Real.exp (-((Real.log ((⌊L / 16⌋₊ : ℝ) + 1) - 1 - Real.log (⌈Real.sqrt L⌉₊ : ℝ)) / 8))
      ≤ Real.exp (1 + Real.log L * (-(1 / 60 : ℝ))) := Real.exp_le_exp.mpr hexp
    _ = Real.exp 1 * L ^ (-(1 / 60 : ℝ)) := by rw [Real.exp_add, Real.rpow_def_of_pos hL0]
    _ ≤ 3 * L ^ (-(1 / 60 : ℝ)) := by
        have := Real.exp_one_lt_d9
        have hp : 0 ≤ L ^ (-(1 / 60 : ℝ)) := Real.rpow_nonneg hL0.le _
        nlinarith

theorem params_T3 (L : ℝ) (hL : (9 : ℝ) ^ 10 ≤ L) :
    2 / (4 : ℝ) ^ ⌈Real.sqrt L⌉₊ ≤ 2 * L ^ (-(1 / 60 : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have h1 : L ^ (1 / 60 : ℝ) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h2 : Real.sqrt L ≤ (⌈Real.sqrt L⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : ((⌈Real.sqrt L⌉₊ : ℕ) : ℝ) ≤ (4 : ℝ) ^ ⌈Real.sqrt L⌉₊ := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have hp : 0 < L ^ (1 / 60 : ℝ) := Real.rpow_pos_of_pos hL0 _
  rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) hp (h1.trans (h2.trans h3))

theorem sqrt_sqrt_rpow (L : ℝ) (hL : 0 ≤ L) :
    Real.sqrt (Real.sqrt (L ^ (1 / 10 : ℝ))) = L ^ (1 / 40 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL, ← Real.rpow_mul hL]
  norm_num

theorem params_T4 (L : ℝ) (hL : (9 : ℝ) ^ 10 ≤ L) :
    Real.sqrt 70 / Real.sqrt (Real.sqrt (L ^ (1 / 10 : ℝ))) * (2 / Real.log 2) *
      (1 + Real.log (2 * (⌊L / 16⌋₊ : ℝ))) ≤ 3267 * L ^ (-(1 / 60 : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  rw [sqrt_sqrt_rpow L hL0.le]
  have hj : (1 : ℝ) ≤ (⌊L / 16⌋₊ : ℝ) := by
    have : 1 ≤ ⌊L / 16⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hlog : Real.log (2 * (⌊L / 16⌋₊ : ℝ)) ≤ Real.log L := by
    apply Real.log_le_log (by positivity)
    have := Nat.floor_le (by positivity : 0 ≤ L / 16)
    linarith
  have hlogL : Real.log L ≤ 120 * L ^ (1 / 120 : ℝ) := by
    calc Real.log L ≤ L ^ (1 / 120 : ℝ) / (1 / 120) :=
          Real.log_le_rpow_div hL0.le (by norm_num)
      _ = 120 * L ^ (1 / 120 : ℝ) := by ring
  have hA : (L ^ (1 / 40 : ℝ))⁻¹ ≤ L ^ (-(1 / 60 : ℝ)) := by
    rw [← Real.rpow_neg hL0.le]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hB : (L ^ (1 / 40 : ℝ))⁻¹ * L ^ (1 / 120 : ℝ) = L ^ (-(1 / 60 : ℝ)) := by
    rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]; norm_num
  have h70 : Real.sqrt 70 ≤ 9 := by
    rw [show (9 : ℝ) = Real.sqrt (9 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hl2 : 2 / Real.log 2 ≤ 3 := by
    have := Real.log_two_gt_d9
    rw [div_le_iff₀ (by linarith)]; linarith
  have hpos40 : 0 < L ^ (1 / 40 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hP : 0 ≤ L ^ (-(1 / 60 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hinv0 : 0 ≤ (L ^ (1 / 40 : ℝ))⁻¹ := inv_nonneg.mpr hpos40.le
  have hfac : (1 + Real.log (2 * (⌊L / 16⌋₊ : ℝ))) * (L ^ (1 / 40 : ℝ))⁻¹ ≤
      121 * L ^ (-(1 / 60 : ℝ)) := by
    calc (1 + Real.log (2 * (⌊L / 16⌋₊ : ℝ))) * (L ^ (1 / 40 : ℝ))⁻¹
        ≤ (1 + 120 * L ^ (1 / 120 : ℝ)) * (L ^ (1 / 40 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) hinv0
      _ = (L ^ (1 / 40 : ℝ))⁻¹ + 120 * ((L ^ (1 / 40 : ℝ))⁻¹ * L ^ (1 / 120 : ℝ)) := by ring
      _ ≤ L ^ (-(1 / 60 : ℝ)) + 120 * L ^ (-(1 / 60 : ℝ)) := by rw [hB]; linarith
      _ = 121 * L ^ (-(1 / 60 : ℝ)) := by ring
  have hc : 0 ≤ Real.sqrt 70 * (2 / Real.log 2) := by positivity
  calc Real.sqrt 70 / L ^ (1 / 40 : ℝ) * (2 / Real.log 2) *
        (1 + Real.log (2 * (⌊L / 16⌋₊ : ℝ)))
      = (Real.sqrt 70 * (2 / Real.log 2)) *
          ((1 + Real.log (2 * (⌊L / 16⌋₊ : ℝ))) * (L ^ (1 / 40 : ℝ))⁻¹) := by ring
    _ ≤ (Real.sqrt 70 * (2 / Real.log 2)) * (121 * L ^ (-(1 / 60 : ℝ))) :=
        mul_le_mul_of_nonneg_left hfac hc
    _ ≤ (9 * 3) * (121 * L ^ (-(1 / 60 : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h70 hl2 (by positivity) (by norm_num))
          (by positivity)
    _ = 3267 * L ^ (-(1 / 60 : ℝ)) := by ring

theorem params_T5 (L : ℝ) (hL : (9 : ℝ) ^ 10 ≤ L) :
    2 * (⌊L / 16⌋₊ : ℝ) * Real.sqrt 6 / Real.sqrt ((2 : ℝ) ^ ⌈Real.sqrt L⌉₊) ≤
      L ^ (-(1 / 60 : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hs := sqrt_ge_of_le L hL
  have hj₀ : Real.sqrt L ≤ (⌈Real.sqrt L⌉₊ : ℝ) := Nat.le_ceil _
  have h576 : 576 ≤ ⌈Real.sqrt L⌉₊ := by
    have : (576 : ℝ) ≤ (⌈Real.sqrt L⌉₊ : ℝ) := by norm_num at hs; linarith
    exact_mod_cast this
  have h8 := pow_eight_le_two_pow _ h576
  have hden : L ^ 2 ≤ Real.sqrt ((2 : ℝ) ^ ⌈Real.sqrt L⌉₊) := by
    have e1 : L ^ 2 = Real.sqrt (L ^ 4) := by
      rw [show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [e1]
    apply Real.sqrt_le_sqrt
    have h1 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
    have h2 : L ^ 4 ≤ (⌈Real.sqrt L⌉₊ : ℝ) ^ 8 := by
      calc L ^ 4 = (Real.sqrt L ^ 2) ^ 4 := by rw [h1]
        _ = Real.sqrt L ^ 8 := by ring
        _ ≤ (⌈Real.sqrt L⌉₊ : ℝ) ^ 8 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hj₀ 8
    linarith
  have hnum : 2 * (⌊L / 16⌋₊ : ℝ) * Real.sqrt 6 ≤ 3 * L / 8 := by
    have h1 := Nat.floor_le (by positivity : 0 ≤ L / 16)
    have h6 : Real.sqrt 6 ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h0 : (0 : ℝ) ≤ (⌊L / 16⌋₊ : ℝ) := Nat.cast_nonneg _
    nlinarith [Real.sqrt_nonneg 6]
  have hL2 : 0 < L ^ 2 := by positivity
  calc 2 * (⌊L / 16⌋₊ : ℝ) * Real.sqrt 6 / Real.sqrt ((2 : ℝ) ^ ⌈Real.sqrt L⌉₊)
      ≤ (3 * L / 8) / L ^ 2 := div_le_div₀ (by positivity) hnum hL2 hden
    _ ≤ L ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, div_le_iff₀ hL2]
        field_simp
        nlinarith
    _ ≤ L ^ (-(1 / 60 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)

/-- Display (d:minor-short), from the prime count `RVPrimeCount κ` (Brun–Titchmarsh in
short intervals with constant `2κ`) with Chebyshev's bounds and the Chinese remainder theorem in
place of Mertens' estimate; constant `C = 4000κ`. -/
theorem minorShort_of_count {κ : ℝ} (hκ : 1 ≤ κ) (hRV : RVPrimeCount κ) : MinorShort := by
  have hκ0 : 0 ≤ κ := by linarith
  refine ⟨4000 * κ, by linarith, ?_⟩
  intro H hH α hα ε hε
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hL0 : 0 < Real.log H := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have htriv : ∀ Y : ℕ, 1 ≤ Y → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      (Y : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 Y, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
        f (x + h) * Complex.exp (↑(2 * Real.pi * (α * ((x + h : ℕ) : ℝ))) * Complex.I)‖ ≤ 1 := by
    intro Y hY f hf1
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
    have hterm : ∀ x : ℕ, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
        f (x + h) * Complex.exp (↑(2 * Real.pi * (α * ((x + h : ℕ) : ℝ))) * Complex.I)‖ ≤ 1 := by
      intro x
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hs : ‖∑ h ∈ Finset.Icc 1 H,
          f (x + h) * Complex.exp (↑(2 * Real.pi * (α * ((x + h : ℕ) : ℝ))) * Complex.I)‖ ≤ H := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ h ∈ Finset.Icc 1 H,
              ‖f (x + h) * Complex.exp (↑(2 * Real.pi * (α * ((x + h : ℕ) : ℝ))) * Complex.I)‖
            ≤ ∑ h ∈ Finset.Icc 1 H, (1 : ℝ) := Finset.sum_le_sum (fun h _ =>
              norm_mul_le_one (hf1 _) (le_of_eq (norm_ephase (α * ((x + h : ℕ) : ℝ)))))
          _ = H := by simp
      calc (H : ℝ)⁻¹ * ‖∑ h ∈ Finset.Icc 1 H,
            f (x + h) * Complex.exp (↑(2 * Real.pi * (α * ((x + h : ℕ) : ℝ))) * Complex.I)‖
          ≤ (H : ℝ)⁻¹ * H := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1 := inv_mul_cancel₀ hH0.ne'
    calc (Y : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 Y, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
          f (x + h) * Complex.exp (↑(2 * Real.pi * (α * ((x + h : ℕ) : ℝ))) * Complex.I)‖
        ≤ (Y : ℝ)⁻¹ * ∑ x ∈ Finset.Icc 1 Y, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hterm x)) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
          exact inv_mul_cancel₀ hY0.ne'
  by_cases hLbig : (9 : ℝ) ^ 10 ≤ Real.log H
  · set L := Real.log (H : ℝ) with hLdef
    have hL1 : 1 ≤ L := le_trans (by norm_num) hLbig
    have hs := sqrt_ge_of_le L hLbig
    have hT1 := params_T1 L hLbig
    have hT3 := params_T3 L hLbig
    have hT4 := params_T4 L hLbig
    have hT5 := params_T5 L hLbig
    set W : ℝ := L ^ (1 / 10 : ℝ) with hWdef
    set j₀ : ℕ := ⌈Real.sqrt L⌉₊ with hj₀def
    set j₁ : ℕ := ⌊L / 16⌋₊ with hj₁def
    set Q : ℕ := ⌊Real.sqrt (H : ℝ)⌋₊ with hQdef
    set M : ℝ := ∏ p ∈ (Finset.Ioc (4 ^ j₀) (4 ^ j₁)).filter Nat.Prime, (p : ℝ) with hMdef
    refine ⟨max H ⌈(M + H) / ε⌉₊, fun Y hY f hf hf1 => ?_⟩
    have hHY : H ≤ Y := le_trans (le_max_left _ _) hY
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have hj₀ge : Real.sqrt L ≤ j₀ := Nat.le_ceil _
    have hj₀lt : (j₀ : ℝ) < Real.sqrt L + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg L)
    have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
    have hs' : (64 : ℝ) ≤ Real.sqrt L := by norm_num at hs; linarith
    have hj : 7 ≤ j₀ := by
      have : (7 : ℝ) ≤ j₀ := by linarith
      exact_mod_cast this
    have hjj : j₀ ≤ j₁ := by
      apply Nat.le_floor
      nlinarith
    have hW9 : 9 ≤ W := by
      have h : ((9 : ℝ) ^ 10) ^ (1 / 10 : ℝ) ≤ W := Real.rpow_le_rpow (by positivity) hLbig (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h
    have hWsqrt : W ≤ Real.sqrt L := by
      rw [hWdef, Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hWL : W ≤ L := by
      calc W ≤ L ^ (1 : ℝ) := by
            rw [hWdef]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = L := Real.rpow_one L
    have hWP : W ≤ (4 : ℝ) ^ j₀ := by
      have : ((j₀ : ℕ) : ℝ) ≤ (4 : ℝ) ^ j₀ := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      linarith
    have hHexp : (H : ℝ) = Real.exp L := (Real.exp_log hH0).symm
    have hsqrtH : Real.sqrt (H : ℝ) = Real.exp (L / 2) := by
      rw [hHexp, show Real.exp L = Real.exp (L / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
      exact Real.sqrt_sq (Real.exp_pos _).le
    have h4 : (4 : ℝ) ^ j₁ ≤ Real.exp (L / 8) := by
      have hl4 : Real.log 4 ≤ 2 := by rw [log_four]; have := Real.log_two_lt_d9; linarith
      have hj₁le : (j₁ : ℝ) ≤ L / 16 := Nat.floor_le (by positivity)
      have hl40 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      calc (4 : ℝ) ^ j₁ = Real.exp (j₁ * Real.log 4) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (L / 8) := Real.exp_le_exp.mpr (by nlinarith)
    have hQle : (Q : ℝ) ≤ Real.sqrt H := Nat.floor_le (Real.sqrt_nonneg _)
    have hQlt : Real.sqrt H < Q + 1 := Nat.lt_floor_add_one _
    have hQ1 : 1 ≤ Q := by
      apply Nat.le_floor
      rw [hsqrtH]; push_cast; exact Real.one_le_exp (by positivity)
    have hexp38 : 2 ≤ Real.exp (3 * L / 8) := by
      have := Real.add_one_le_exp (3 * L / 8); linarith
    have hexpL : L ≤ Real.exp (3 * L / 8) := by
      have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * L / 8)
      nlinarith
    have hsplitexp : Real.exp (L / 2) = Real.exp (L / 8) * Real.exp (3 * L / 8) := by
      rw [← Real.exp_add]; ring_nf
    have hPQ : 2 * 4 ^ j₁ ≤ Q + 1 := by
      have h : ((2 * 4 ^ j₁ : ℕ) : ℝ) < ((Q + 1 : ℕ) : ℝ) := by
        push_cast
        have := mul_le_mul_of_nonneg_left hexp38 (Real.exp_pos (L / 8)).le
        linarith
      exact_mod_cast h.le
    have hPQH : (4 : ℝ) ^ j₁ * Q * Real.sqrt W ≤ H := by
      have hsW : Real.sqrt W ≤ W := by
        calc Real.sqrt W ≤ Real.sqrt (W ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = W := Real.sqrt_sq (by linarith)
      calc (4 : ℝ) ^ j₁ * Q * Real.sqrt W ≤
            Real.exp (L / 8) * Real.exp (L / 2) * Real.exp (3 * L / 8) := by
            apply mul_le_mul (mul_le_mul h4 (hQle.trans hsqrtH.le) (Nat.cast_nonneg _)
              (Real.exp_pos _).le) (by linarith) (Real.sqrt_nonneg _) (by positivity)
        _ = Real.exp L := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ = H := hHexp.symm
    have hme := minor_explicit_s hκ hRV α H Y Q j₀ j₁ W f hf hf1 (by omega) hHY hQ1 hW9 hj hjj hWP
      hPQ hPQH (fun q' hq' hqW a' => hα q' hq' hqW a')
    rw [← hMdef] at hme
    have hT2 : (M + H) / Y ≤ ε := by
      have hM0 : 0 ≤ M := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
      have h1 : (M + H) / ε ≤ Y := by
        calc (M + H) / ε ≤ ⌈(M + H) / ε⌉₊ := Nat.le_ceil _
          _ ≤ Y := by exact_mod_cast le_trans (le_max_right _ _) hY
      rw [div_le_iff₀ hε] at h1
      rw [div_le_iff₀ hY0]; linarith
    have hP : 0 ≤ L ^ (-(1 / 60 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hT4' := mul_le_mul_of_nonneg_left hT4 hκ0
    have hT5' := mul_le_mul_of_nonneg_left hT5 hκ0
    have hκL := mul_le_mul_of_nonneg_right hκ hP
    calc _ ≤ _ := hme
      _ ≤ 4000 * κ * L ^ (-(1 / 60 : ℝ)) + ε := by linarith
  · refine ⟨1, fun Y hY f _ hf1 => ?_⟩
    have h1 := htriv Y hY f hf1
    have hLle : Real.log H ^ (1 / 60 : ℝ) ≤ 9 := by
      calc Real.log H ^ (1 / 60 : ℝ) ≤ ((9 : ℝ) ^ 10) ^ (1 / 60 : ℝ) :=
            Real.rpow_le_rpow hL0.le (le_of_lt (not_le.mp hLbig)) (by norm_num)
        _ = (9 : ℝ) ^ ((10 : ℝ) * (1 / 60)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (9 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 9 := Real.rpow_one 9
    have hpos : 0 < Real.log H ^ (1 / 60 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have h2 : (1 : ℝ) ≤ 4000 * Real.log H ^ (-(1 / 60 : ℝ)) := by
      rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
    have h3 := mul_le_mul_of_nonneg_right hκ
      (by positivity : (0 : ℝ) ≤ 4000 * Real.log H ^ (-(1 / 60 : ℝ)))
    linarith

end

end GelfondSarnak.Morphic
