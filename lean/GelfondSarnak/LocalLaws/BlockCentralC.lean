import GelfondSarnak.LocalLaws.BlockCentralB

set_option autoImplicit false

/-!
# Paper, Lemma `cllt:blockcentral`, part C: replacing the score by the window sum

"For `n ≥ Xφ^{-w/(2s)}` the polynomial is positive and its highest occupied index lies between
`L - w/2 - O_P(1)` and `L + O_P(1)` [...]. Thus `f(P(n)) = Z + μt + O_F(w)` [...]. For smaller
`n` the difference is `O_{F,P}(L)` [...]. Therefore replacing the score by `Z + μt` costs
`O(|θ|w)` in the characteristic function."

`bc_mean_replace` is the finite form, with an explicit top `T` (`P(n) < F_T` on the sample) and
the bad inputs `P(n) < F_{p+t+m-2}`; the polynomial bounds are `bc_poly_upper`, `bc_poly_lower`.
-/

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration Filter
open scoped goldenRatio
open Classical

/-! ### Polynomial growth -/

/-- `|P(n)| ≤ C_P n^s` (copied from `ost_poly_bound`, `LocalLaws.OstSmallArcA`). -/
theorem bc_poly_upper {P : Polynomial ℚ} (hP : IntegerValued P) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ n : ℕ, 1 ≤ n → |(intEval P n : ℝ)| ≤ CP * (n : ℝ) ^ P.natDegree := by
  refine ⟨∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|, by positivity, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ := hP n
  have hI : intEval P n = m := by unfold intEval; rw [hm]; simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hev : ((P.eval (n : ℚ) : ℚ) : ℝ) =
      ∑ i ∈ range (P.natDegree + 1), (P.coeff i : ℝ) * (n : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range]; push_cast; rfl
  have hval : (intEval P n : ℝ) = ((P.eval (n : ℚ) : ℚ) : ℝ) := by rw [hI, hm]; simp
  rw [hval, hev, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact pow_le_pow_right₀ hn1 (by have := Finset.mem_range.mp hi; omega)

/-- `P(n) ≥ c_P n^s` for all large `n`. -/
theorem bc_poly_lower {P : Polynomial ℚ} (hP : IntegerValued P)
    (hlead : 0 < P.leadingCoeff) :
    ∃ cP : ℝ, 0 < cP ∧ ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → cP * (n : ℝ) ^ P.natDegree ≤ intEval P n := by
  set Q := mixedRealPoly P with hQ
  have hnd : Q.natDegree = P.natDegree := by
    rw [hQ, mixedRealPoly, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
  have hlc : Q.leadingCoeff = (P.leadingCoeff : ℝ) := by
    rw [hQ, mixedRealPoly, Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℝ).injective]
    rfl
  have hlc0 : (0 : ℝ) < P.leadingCoeff := by exact_mod_cast hlead
  have hequiv := Polynomial.isEquivalent_atTop_lead Q
  have hev := hequiv.isLittleO.def (c := 1 / 2) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop (0 : ℝ)))
  refine ⟨P.leadingCoeff / 2, by positivity, ⌈x₀⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hx : x₀ ≤ (n : ℝ) := by
    have := Nat.le_ceil x₀
    have : ((⌈x₀⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  obtain ⟨h1, h2⟩ := hx₀ n hx
  rw [mixed_intEval_cast_real (fun k _ => hP k) hn1]
  rw [hlc, hnd] at h1
  have hv : 0 ≤ (P.leadingCoeff : ℝ) * (n : ℝ) ^ P.natDegree := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv] at h1
  simp only [Pi.sub_apply] at h1
  have := (abs_le.1 h1).1
  linarith

/-! ### The top index -/

lemma bc_top_lt {y T : ℕ} (hT : 2 ≤ T) (hy : y < Nat.fib T) : fibTop y < T := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · unfold fibTop; simp; omega
  · by_contra h
    push Not at h
    have hd := (fib_lt_fib_iff (by omega)).1 hy (fibTop y) h
    rw [fibDigit_eq_zero] at hd
    exact hd (fib_top_mem hy0)

lemma bc_top_ge {y h : ℕ} (hy : Nat.fib h ≤ y) : h ≤ fibTop y := by
  by_contra hc
  push Not at hc
  have hlt : y < Nat.fib (fibTop y + 1) := (fib_lt_fib_iff (by omega)).2 fun i hi => by
    rw [fibDigit_eq_zero]; intro hm; have := fib_zeck_le_top hm; omega
  have := Nat.fib_mono (show fibTop y + 1 ≤ h by omega)
  omega

/-! ### The score and the window sum over `J` -/

lemma bc_F_le {m : ℕ} (F : (Fin m → ℕ) → ℤ) (W : Fin m → ℕ) (hW : ∀ s, W s ≤ 1) :
    |(F W : ℝ)| ≤ bcHb F 0 := by
  have hW' : W = bcWord (fun s => (⟨W s, by have := hW s; omega⟩ : Fin 2)) := by
    funext s; rfl
  have := bcHb_ge F 0 (fun s => (⟨W s, by have := hW s; omega⟩ : Fin 2))
  rw [sub_zero, ← hW'] at this
  exact this

lemma bc_win_le (m i y : ℕ) (s : Fin m) : blockWin m i y s ≤ 1 := fibDigit_le_one _ _

/-- The window sum `∑_{i ∈ J} F(…)`, `J = [p, p + t)`, of the input digits. -/
lemma bc_Z_add {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (P : Polynomial ℚ) (p t n : ℕ) :
    bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t =
      ∑ k ∈ range t, (F (fun s : Fin m => blockInputDigit P (fun _ _ => 0) n (p + k + s)) : ℝ) := by
  unfold bcZd
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

lemma bc_input_le (P : Polynomial ℚ) (n i : ℕ) : blockInputDigit P (fun _ _ => 0) n i ≤ 1 := by
  unfold blockInputDigit; split_ifs
  · exact fibDigit_le_one _ _
  · simp

lemma bc_Z_abs {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (P : Polynomial ℚ) (p t n : ℕ) :
    |bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t| ≤ bcHb F 0 * t := by
  rw [bc_Z_add]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range t, |(F (fun s : Fin m => blockInputDigit P (fun _ _ => 0) n (p + k + s)) : ℝ)|
      ≤ ∑ _k ∈ range t, bcHb F 0 :=
        sum_le_sum fun k _ => bc_F_le F _ fun s => bc_input_le P n _
    _ = bcHb F 0 * t := by rw [sum_const, card_range, nsmul_eq_mul]; ring

lemma bc_score_abs {m : ℕ} (F : (Fin m → ℕ) → ℤ) (v : ℤ) {T : ℕ} (hT : 2 ≤ T)
    (hv : v < Nat.fib T) : |(blockScore m F v : ℝ)| ≤ bcHb F 0 * T := by
  unfold blockScore
  split_ifs with h0
  · have hy : v.toNat < Nat.fib T := by omega
    have htop := bc_top_lt hT hy
    unfold blockF
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Icc 2 (fibTop v.toNat + 1 - m), |(F (blockWin m i v.toNat) : ℝ)|
        ≤ ∑ _i ∈ Icc 2 (fibTop v.toNat + 1 - m), bcHb F 0 :=
          sum_le_sum fun i _ => bc_F_le F _ (bc_win_le m i _)
      _ = bcHb F 0 * (Icc 2 (fibTop v.toNat + 1 - m)).card := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ bcHb F 0 * T := by
          gcongr
          · linarith [bcHb_one F 0]
          · rw [Nat.card_Icc]; omega
  · simp only [Int.cast_zero, abs_zero]
    have := bcHb_one F 0
    positivity

/-- On a good input (`F_{p+t+m-2} ≤ P(n) < F_T`) the score and the window sum over `J` differ
by at most `H_F (T - t)`. -/
lemma bc_score_good {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (P : Polynomial ℚ) (p t n T : ℕ)
    (hp : 2 ≤ p) (hT : 2 ≤ T) (h0 : 0 ≤ intEval P n)
    (hlo : (Nat.fib (p + t + m - 2) : ℤ) ≤ intEval P n) (hhi : intEval P n < Nat.fib T) :
    |(blockScore m F (intEval P n) : ℝ) -
        (bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t)| ≤
      bcHb F 0 * ((T : ℝ) - t) := by
  set y := (intEval P n).toNat with hy
  have hy1 : Nat.fib (p + t + m - 2) ≤ y := by omega
  have hy2 : y < Nat.fib T := by omega
  have htop1 : p + t + m - 2 ≤ fibTop y := by
    rcases Nat.eq_zero_or_pos (p + t + m - 2) with h | h
    · omega
    · exact bc_top_ge hy1
  have htop2 := bc_top_lt hT hy2
  have hsub : Ico p (p + t) ⊆ Icc 2 (fibTop y + 1 - m) := by
    intro i hi; simp only [mem_Ico, mem_Icc] at hi ⊢; omega
  have hZ : bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t =
      ∑ i ∈ Ico p (p + t), (F (blockWin m i y) : ℝ) := by
    rw [bc_Z_add, sum_Ico_eq_sum_range, show p + t - p = t by omega]
    refine sum_congr rfl fun k _ => ?_
    congr 2
    funext s
    unfold blockInputDigit blockWin
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
  have hS : (blockScore m F (intEval P n) : ℝ) = ∑ i ∈ Icc 2 (fibTop y + 1 - m),
      (F (blockWin m i y) : ℝ) := by
    unfold blockScore blockF
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    push_cast; rfl
  rw [hZ, hS, ← sum_sdiff hsub, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Icc 2 (fibTop y + 1 - m) \ Ico p (p + t), |(F (blockWin m i y) : ℝ)|
      ≤ ∑ _i ∈ Icc 2 (fibTop y + 1 - m) \ Ico p (p + t), bcHb F 0 :=
        sum_le_sum fun i _ => bc_F_le F _ (bc_win_le m i _)
    _ = bcHb F 0 * ((Icc 2 (fibTop y + 1 - m) \ Ico p (p + t)).card : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ bcHb F 0 * ((T : ℝ) - t) := by
        gcongr
        · linarith [bcHb_one F 0]
        · rw [card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Ico]
          have : fibTop y + 1 - m + 1 - 2 - (p + t - p) ≤ T - t := by omega
          have h2 : ((fibTop y + 1 - m + 1 - 2 - (p + t - p) : ℕ) : ℝ) ≤ ((T - t : ℕ) : ℝ) := by
            exact_mod_cast this
          refine h2.trans ?_
          rw [Nat.cast_sub (by omega)]

/-! ### Replacing the score by the window sum in the characteristic function -/

/-- `|e(x) − 1| ≤ 2π|x|` (copied from `ost_norm_eR_sub_one`, `LocalLaws.OstSmallArcA`). -/
theorem bc_norm_eR_sub_one (x : ℝ) : ‖eR x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  have he : eR x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold eR; congr 1; push_cast; ring
  rw [he]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

lemma bc_eR_norm (x : ℝ) : ‖eR x‖ = 1 := by
  unfold eR
  rw [show (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma bc_eR_sub (a b : ℝ) : ‖eR a - eR b‖ ≤ 2 * Real.pi * |a - b| := by
  have e : eR a - eR b = eR b * (eR (a - b) - 1) := by
    unfold eR
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [e, norm_mul, bc_eR_norm, one_mul]
  exact bc_norm_eR_sub_one _

/-- The score in the characteristic function may be replaced by `Z + μt` at the cost
`2π|θ| H_F ((T - t) + (T + t) #bad/B)`, where the bad inputs are those with
`P(n) < F_{p+t+m-2}` and all sample inputs satisfy `P(n) < F_T`. -/
theorem bc_mean_replace {m : ℕ} (F : (Fin m → ℕ) → ℤ) (μ : ℝ) (P : Polynomial ℚ) (ps : Bool)
    (X θ : ℝ) (p t T : ℕ) (hp : 2 ≤ p) (hT : 2 ≤ T) (htT : t ≤ T)
    (hup : ∀ n ∈ blockSample ps X, intEval P n < Nat.fib T) :
    ‖blockMean ps X (fun n => eR (θ * (blockScore m F (intEval P n) : ℝ))) -
        blockMean ps X (fun n => eR (θ *
          (bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t)))‖ ≤
      2 * Real.pi * |θ| * bcHb F 0 * (((T : ℝ) - t) + ((T : ℝ) + t) *
        (((blockSample ps X).filter (fun n => intEval P n < Nat.fib (p + t + m - 2))).card /
          ((blockSample ps X).card : ℝ))) := by
  set S := blockSample ps X with hS
  set B := ((S.card : ℕ) : ℝ) with hB
  set Bad := S.filter (fun n => intEval P n < Nat.fib (p + t + m - 2)) with hBad
  have hH := bcHb_one F 0
  have hTt : (t : ℝ) ≤ T := by exact_mod_cast htT
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hSe : S = ∅ := Finset.card_eq_zero.1 h0
    unfold blockMean
    rw [← hS, hSe]
    simp only [Finset.sum_empty, mul_zero, sub_zero, norm_zero, card_empty]
    have : 0 ≤ ((T : ℝ) - t) := by linarith
    positivity
  have hBpos : 0 < B := by rw [hB]; exact_mod_cast hpos
  unfold blockMean
  rw [← hS, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ n ∈ S, ‖eR (θ * (blockScore m F (intEval P n) : ℝ)) - eR (θ *
      (bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t))‖ ≤
      2 * Real.pi * |θ| * bcHb F 0 * ((T : ℝ) - t) +
        (if n ∈ Bad then 2 * Real.pi * |θ| * bcHb F 0 * ((T : ℝ) + t) else 0) := by
    intro n hn
    refine (bc_eR_sub _ _).trans ?_
    rw [← mul_sub, abs_mul]
    by_cases hb : n ∈ Bad
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      have h1 := bc_score_abs F (intEval P n) hT (hup n hn)
      have h2 := bc_Z_abs F μ P p t n
      have h3 : |(blockScore m F (intEval P n) : ℝ) -
          (bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t)| ≤
          bcHb F 0 * ((T : ℝ) + t) := by
        refine (abs_sub _ _).trans ?_; nlinarith
      have h4 : 0 ≤ 2 * Real.pi * |θ| * bcHb F 0 * ((T : ℝ) - t) := by
        have : 0 ≤ (T : ℝ) - t := by linarith
        have := Real.pi_pos
        positivity
      have h5 : 0 ≤ 2 * Real.pi * |θ| := by have := Real.pi_pos; positivity
      nlinarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), add_zero]
      have hgood : ¬ intEval P n < Nat.fib (p + t + m - 2) := by
        intro h; exact hb (by rw [hBad, mem_filter]; exact ⟨hn, h⟩)
      push Not at hgood
      have h0 : 0 ≤ intEval P n := le_trans (by positivity) hgood
      have h3 := bc_score_good F μ P p t n T hp hT h0 hgood (hup n hn)
      have h5 : 0 ≤ 2 * Real.pi * |θ| := by have := Real.pi_pos; positivity
      calc 2 * Real.pi * (|θ| * |(blockScore m F (intEval P n) : ℝ) -
            (bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t)|)
          = 2 * Real.pi * |θ| * |(blockScore m F (intEval P n) : ℝ) -
            (bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t)| := by ring
        _ ≤ 2 * Real.pi * |θ| * (bcHb F 0 * ((T : ℝ) - t)) := mul_le_mul_of_nonneg_left h3 h5
        _ = _ := by ring
  have hsum := (norm_sum_le _ _).trans (sum_le_sum hterm)
  have hfb : S.filter (fun a => a ∈ Bad) = Bad := by
    ext n; rw [hBad]; simp only [mem_filter]; tauto
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul,
    hfb] at hsum
  rw [← hB]
  calc B⁻¹ * ‖∑ n ∈ S, (eR (θ * (blockScore m F (intEval P n) : ℝ)) - eR (θ *
      (bcZd m F μ p t (fun i => blockInputDigit P (fun _ _ => 0) n i) + μ * t)))‖
      ≤ B⁻¹ * ((S.card : ℝ) * (2 * Real.pi * |θ| * bcHb F 0 * ((T : ℝ) - t)) +
          (Bad.card : ℝ) * (2 * Real.pi * |θ| * bcHb F 0 * ((T : ℝ) + t))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hBpos.le)
    _ = 2 * Real.pi * |θ| * bcHb F 0 * (((T : ℝ) - t) + ((T : ℝ) + t) * ((Bad.card : ℝ) / B)) := by
        rw [← hB]; field_simp

end GelfondSarnak.LocalLaws
