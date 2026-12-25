import GelfondSarnak.LocalLaws.MixedLargeQTSum

/-!
# Mixed character bounds, case Q: the slope tests at fixed multipliers

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Slope and
original-offset tests in case Q": "Write `l = 0` for the first test … The multiplied phase is
`uβ` with `y' = y + x` and `β = a B₀ (k (D₀/T') m_i P'(m_i y') + (l/R) m_g P'(m_g y'))`. The
denominator divides `R_1` and hence `M_b`."

For a shape `mixedQShapeOf s _ q _ n_g _ cs` and a multiplier vector `m_v : Fin n_g → ℤ`
(`m_v = (m_1)` in Type I, `(m_1, m_2)` in Type II), the slope of group `i` at `(y, u)` is
`Ω_i = B₀ D₀ u m_i P'(m_i (y + x))`. This file contains:

* `qtBeta`: the rational phase `β_τ(y) = (k D₀/Q^h) E_{m_i}(y') + (l D₀/T_*) E_{m_g}(y')` of the
  test `τ = (i, h, k, l)`, with `phase_τ = u β_τ(y)` (`qt_phase_eq`) and `β_τ(y) M_b ∈ ℤ`
  (`qt_beta_Mb`);
* `qtPoly`: the same as a polynomial in `y'`, its degree and its coefficient of `y'^{s−1}`
  (`qtPoly_coeff`);
* the parameter facts `e ≤ h_* ≤ H_1` (`e = ⌈(1/4) log_Q N⌉`), `D₀ R = T_*`, `R ≥ N^{1/4}`;
* `qt_core`: the failure mass at fixed multipliers is at most
  `∑_{valid τ} U (4/A²) (∑_{j,j'<A} #{y : (j − j') β_τ(y) ∈ ℤ} + A² N^{-20} #Gd)`, `A = ⌊Q^{40}/8⌋`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration Polynomial

/-! ## 1. Parameters -/

/-- `e = ⌈(1/4) log_Q N⌉ ≤ h_*`. -/
theorem qt_e_le_hstar {q s : ℕ} (hs : 1 ≤ s) {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N) :
    mixedQExp q ε N (1 / 4) ≤ mixedQHstar q s ε N := by
  have hm := mixedQ_exp_mono (a := 1 / 4) (b := 3 / 4) hε (by norm_num) (by norm_num) h
  unfold mixedQHstar
  split_ifs with h1
  · exact le_refl _
  · have : mixedQExp q ε N (3 / 4) ≤ s * mixedQExp q ε N (3 / 4) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- `e ≤ H_1`. -/
theorem qt_e_le_H1 {q s : ℕ} (hs : 1 ≤ s) {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N) :
    mixedQExp q ε N (1 / 4) ≤ mixedQH1 q s ε N :=
  (qt_e_le_hstar hs hε h).trans (mixedQ_hstar_le hε h)

/-- `R = Q^e ≥ N^{1/4}`. -/
theorem qt_R_ge {q : ℕ} {ε N : ℝ} (h : MixedQScaleOK q ε N) :
    N ^ (1 / 4 : ℝ) ≤ (mixedQRadix q ε N : ℝ) ^ mixedQExp q ε N (1 / 4) := by
  set Q : ℝ := (mixedQRadix q ε N : ℝ) with hQ
  have hQ1 : 1 < Q := h.Q_gt
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < N := by linarith [h.N_gt]
  have hle : 1 / 4 * Real.logb Q N ≤ (mixedQExp q ε N (1 / 4) : ℝ) := Nat.le_ceil _
  rw [← Real.rpow_natCast]
  calc N ^ (1 / 4 : ℝ) = Q ^ (1 / 4 * Real.logb Q N) := by
        rw [mul_comm, Real.rpow_mul hQ0.le, Real.rpow_logb hQ0 hQ1.ne' hN0]
    _ ≤ Q ^ (mixedQExp q ε N (1 / 4) : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1.le hle

/-! ## 2. The rational phases -/

/-- The polynomial in `y'` of the phase of the test `τ = (i, h, k, l)`:
`(k D₀/Q^h) E_{m_i} + (l D₀/T_*) E_{m_g}`. -/
def qtPoly (P : Polynomial ℚ) (B₀ q s : ℕ) (ε N : ℝ) {ng : ℕ} (g₀ : Fin ng) (mv : Fin ng → ℤ)
    (τ : Fin ng × ℕ × ℤ × ℤ) : Polynomial ℚ :=
  C ((τ.2.2.1 : ℚ) * (mixedQD0 q s ε N : ℚ) / ((mixedQRadix q ε N ^ τ.2.1 : ℕ) : ℚ)) *
      qtE P B₀ (mv τ.1) +
    C ((τ.2.2.2 : ℚ) * (mixedQD0 q s ε N : ℚ) / (mixedQTstar q s ε N : ℚ)) * qtE P B₀ (mv g₀)

/-- The rational phase `β_τ(y)` of the test `τ` at `y` (outer variable `x`). -/
def qtBeta (P : Polynomial ℚ) (B₀ q s : ℕ) (ε N : ℝ) {ng : ℕ} (g₀ : Fin ng) (mv : Fin ng → ℤ)
    (x : ℤ) (τ : Fin ng × ℕ × ℤ × ℤ) (y : ℤ) : ℚ :=
  (qtPoly P B₀ q s ε N g₀ mv τ).eval ((y + x : ℤ) : ℚ)

theorem qtBeta_mul (P : Polynomial ℚ) (B₀ q s : ℕ) (ε N : ℝ) {ng : ℕ} (g₀ : Fin ng)
    (mv : Fin ng → ℤ) (x : ℤ) (τ : Fin ng × ℕ × ℤ × ℤ) (y : ℤ) (a : ℚ) :
    a * qtBeta P B₀ q s ε N g₀ mv x τ y =
      (C a * qtPoly P B₀ q s ε N g₀ mv τ).eval ((y + x : ℤ) : ℚ) := by
  rw [qtBeta, eval_mul, eval_C]

theorem qtPoly_natDegree_le (P : Polynomial ℚ) (B₀ q s : ℕ) (ε N : ℝ) {ng : ℕ} (g₀ : Fin ng)
    (mv : Fin ng → ℤ) (τ : Fin ng × ℕ × ℤ × ℤ) (a : ℚ) :
    (C a * qtPoly P B₀ q s ε N g₀ mv τ).natDegree ≤ P.natDegree - 1 := by
  refine (natDegree_C_mul_le _ _).trans ?_
  unfold qtPoly
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans (qtE_natDegree_le _ _ _)
  · exact (natDegree_C_mul_le _ _).trans (qtE_natDegree_le _ _ _)

/-- The coefficient of `y'^{s−1}` of the phase polynomial. -/
theorem qtPoly_coeff (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (B₀ q s : ℕ) (ε N : ℝ)
    {ng : ℕ} (g₀ : Fin ng) (mv : Fin ng → ℤ) (hmv : ∀ i, mv i ≠ 0) (τ : Fin ng × ℕ × ℤ × ℤ)
    (a : ℚ) :
    (C a * qtPoly P B₀ q s ε N g₀ mv τ).coeff (P.natDegree - 1) =
      a * ((τ.2.2.1 : ℚ) * (mixedQD0 q s ε N : ℚ) / ((mixedQRadix q ε N ^ τ.2.1 : ℕ) : ℚ) *
          ((P.natDegree : ℚ) * ((B₀ : ℚ) * P.leadingCoeff) * (mv τ.1 : ℚ) ^ P.natDegree) +
        (τ.2.2.2 : ℚ) * (mixedQD0 q s ε N : ℚ) / (mixedQTstar q s ε N : ℚ) *
          ((P.natDegree : ℚ) * ((B₀ : ℚ) * P.leadingCoeff) * (mv g₀ : ℚ) ^ P.natDegree)) := by
  unfold qtPoly
  rw [coeff_C_mul, coeff_add, coeff_C_mul, coeff_C_mul, qtE_coeff P hP1 B₀ (hmv _),
    qtE_coeff P hP1 B₀ (hmv _)]

/-- `D₀ R = T_*`. -/
theorem qt_D0_mul_R {q s : ℕ} (hs : 1 ≤ s) {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N) :
    mixedQD0 q s ε N * mixedQRadix q ε N ^ mixedQExp q ε N (1 / 4) = mixedQTstar q s ε N := by
  unfold mixedQD0 mixedQTstar
  rw [← pow_add, Nat.sub_add_cancel (qt_e_le_hstar hs hε h)]

/-- Paper: `cllt:mixed-tests`, case Q: "The denominator divides `R_1` and hence `M_b`":
`β_τ(y) M_b ∈ ℤ` for `1 ≤ h ≤ H_1`. -/
theorem qt_beta_Mb (P : Polynomial ℚ) (B₀ : ℕ) (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1)
    {q s : ℕ} (hs : 1 ≤ s) {ε N : ℝ} (hε : 0 < ε) (hsc : MixedQScaleOK q ε N) {ng : ℕ}
    (g₀ : Fin ng) (mv : Fin ng → ℤ) (x : ℤ) (τ : Fin ng × ℕ × ℤ × ℤ)
    (hτ : τ.2.1 ≤ mixedQH1 q s ε N) (y : ℤ) :
    (qtBeta P B₀ q s ε N g₀ mv x τ y * (mixedQMb q s ε N : ℚ)).den = 1 := by
  set Q : ℕ := mixedQRadix q ε N with hQ
  set e := mixedQExp q ε N (1 / 4) with he
  set hs' := mixedQHstar q s ε N with hhs
  set H := mixedQH1 q s ε N with hH
  have heh : e ≤ hs' := qt_e_le_hstar hs hε hsc
  have heH : e ≤ H := qt_e_le_H1 hs hε hsc
  have hQ0 : (Q : ℚ) ≠ 0 := by
    have : (1 : ℝ) < Q := hsc.Q_gt
    have : 0 < Q := by exact_mod_cast (show (0 : ℝ) < Q by linarith)
    exact_mod_cast this.ne'
  set E₁ := qtEInt P B₀ (mv τ.1) (y + x) with hE₁
  set E₂ := qtEInt P B₀ (mv g₀) (y + x) with hE₂
  have hv : qtBeta P B₀ q s ε N g₀ mv x τ y * (mixedQMb q s ε N : ℚ) =
      ((τ.2.2.1 * (Q ^ (hs' - e) : ℕ) * (Q ^ (H - τ.2.1) : ℕ) * E₁ +
        τ.2.2.2 * (Q ^ (H - e) : ℕ) * E₂ : ℤ) : ℚ) := by
    unfold qtBeta qtPoly
    simp only [eval_add, eval_mul, eval_C]
    rw [← qtEInt_cast P B₀ hB, ← qtEInt_cast P B₀ hB, ← hE₁, ← hE₂]
    unfold mixedQD0 mixedQTstar mixedQMb
    rw [← hQ, ← he, ← hhs, ← hH]
    have e1 : (Q : ℚ) ^ H = (Q : ℚ) ^ τ.2.1 * (Q : ℚ) ^ (H - τ.2.1) := by
      rw [← pow_add, Nat.add_sub_cancel' hτ]
    have e2 : (Q : ℚ) ^ (hs' - e) * (Q : ℚ) ^ H = (Q : ℚ) ^ hs' * (Q : ℚ) ^ (H - e) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    push_cast
    have hQh : (Q : ℚ) ^ τ.2.1 ≠ 0 := pow_ne_zero _ hQ0
    have hQs : (Q : ℚ) ^ hs' ≠ 0 := pow_ne_zero _ hQ0
    rw [add_mul]
    congr 1
    · rw [e1]; field_simp
    · calc (τ.2.2.2 : ℚ) * (Q : ℚ) ^ (hs' - e) / (Q : ℚ) ^ hs' * (E₂ : ℚ) * (Q : ℚ) ^ H
          = (τ.2.2.2 : ℚ) * ((Q : ℚ) ^ (hs' - e) * (Q : ℚ) ^ H) / (Q : ℚ) ^ hs' * (E₂ : ℚ) := by
            ring
        _ = _ := by rw [e2]; field_simp
  rw [hv]; exact Rat.den_intCast _

/-- The phase of the test `τ` at `(y, u)` is `u β_τ(y)`. -/
theorem qt_phase_eq (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (B₀ : ℕ)
    (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) (q : ℕ) (hq : 2 ≤ q) (ng : ℕ)
    (hng : ng = 1 ∨ ng = 2) (cs : MixedShapeConsts) (ε N : ℝ) (mv : Fin ng → ℤ) (x : ℤ)
    (τ : Fin ng × ℕ × ℤ × ℤ) (y u : ℤ) :
    qtPhase (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N
        (fun i => mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u (mv i) y x) τ =
      (u : ℝ) * (qtBeta P B₀ q P.natDegree ε N (mixedQShapeOf P.natDegree hP1 q hq ng hng cs).g₀
        mv x τ y : ℝ) := by
  unfold qtPhase qtBeta qtPoly
  simp only [eval_add, eval_mul, eval_C]
  rw [qt_omega_eq P B₀ _ hB, qt_omega_eq P B₀ _ hB, ← qtEInt_cast P B₀ hB,
    ← qtEInt_cast P B₀ hB]
  simp only [mixedQShapeOf]
  push_cast
  ring

/-! ## 3. The failure mass at fixed multipliers -/

/-- The Fejér length `A = ⌊Q^{40}/8⌋`. -/
def qtA (q : ℕ) (ε N : ℝ) : ℕ := mixedQRadix q ε N ^ 40 / 8

theorem qtA_props {Q : ℕ} (hQ : 2 ≤ Q) :
    1 ≤ Q ^ 40 / 8 ∧ 2 * Real.pi * ((Q ^ 40 / 8 : ℕ) : ℝ) * ((Q : ℝ) ^ 40)⁻¹ ≤ 1 ∧
      (Q : ℝ) ^ 40 / 16 ≤ ((Q ^ 40 / 8 : ℕ) : ℝ) ∧ ((Q ^ 40 / 8 : ℕ) : ℝ) ≤ (Q : ℝ) ^ 40 := by
  have h40 : 2 ^ 40 ≤ Q ^ 40 := Nat.pow_le_pow_left hQ 40
  have hQ0 : (0 : ℝ) < (Q : ℝ) ^ 40 := by positivity
  have hdiv : (Q ^ 40 / 8) * 8 ≤ Q ^ 40 := Nat.div_mul_le_self _ _
  have hdiv2 : Q ^ 40 < (Q ^ 40 / 8 + 1) * 8 := by
    have := Nat.lt_div_mul_add (a := Q ^ 40) (b := 8) (by norm_num); linarith
  have hr1 : (((Q ^ 40 / 8 : ℕ) : ℝ)) * 8 ≤ (Q : ℝ) ^ 40 := by exact_mod_cast hdiv
  have hr2 : (Q : ℝ) ^ 40 < ((Q ^ 40 / 8 : ℕ) + 1 : ℝ) * 8 := by exact_mod_cast hdiv2
  have h2r : (2 : ℝ) ^ 40 ≤ (Q : ℝ) ^ 40 := by exact_mod_cast h40
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_one hQ0]
    nlinarith [Real.pi_lt_four]
  · nlinarith
  · nlinarith

open Classical in
/-- Paper: `cllt:mixed-tests`, case Q, the slope tests at fixed multipliers `m_v` and outer
variable `x`: the failure mass is bounded by the Fejér bound of every valid test. -/
theorem qt_core (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (B₀ : ℕ)
    (hB : ∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) (q : ℕ) (hq : 2 ≤ q) (ng : ℕ)
    (hng : ng = 1 ∨ ng = 2) (cs : MixedShapeConsts) {ε N : ℝ} (hε : 0 < ε)
    (hsc : MixedQScaleOK q ε N) (hQ2 : 2 ≤ mixedQRadix q ε N) (mv : Fin ng → ℤ) (x : ℤ)
    (U : ℕ) (Gd : Finset ℤ) (W : ℤ → ℤ → ℝ) (hW : ∀ y u, 0 ≤ W y u)
    (hmean : ∀ y ∈ Gd, ∀ γ : ℚ, (γ * mixedQMb q P.natDegree ε N).den = 1 →
      ‖intervalMean 1 U (fun u => (W y u : ℂ) * eR ((u : ℝ) * γ)) -
        (if γ.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ)) :
    ∑ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U,
        (if MixedQSlopeTests (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N
            (fun i => mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u (mv i) y x)
          then 0 else W y u) ≤
      ∑ τ ∈ qtIdx (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N,
        (if qtValid (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N τ then
          U * (4 / (qtA q ε N : ℝ) ^ 2) * (∑ j ∈ Finset.range (qtA q ε N),
            ∑ j' ∈ Finset.range (qtA q ε N),
              ((Gd.filter (fun y => (((j : ℚ) - j') * qtBeta P B₀ q P.natDegree ε N
                (mixedQShapeOf P.natDegree hP1 q hq ng hng cs).g₀ mv x τ y).den = 1)).card : ℝ) +
            (qtA q ε N : ℝ) ^ 2 * N ^ (-20 : ℝ) * Gd.card)
        else 0) := by
  set sh := mixedQShapeOf P.natDegree hP1 q hq ng hng cs with hsh
  set Q : ℕ := mixedQRadix q ε N with hQ
  have hQ1 : (1 : ℝ) ≤ (mixedQRadix sh.q ε N : ℝ) := by
    show (1 : ℝ) ≤ (Q : ℝ); exact_mod_cast (show 1 ≤ Q by omega)
  obtain ⟨hA1, hAη, -, -⟩ := qtA_props hQ2
  -- the union bound at every point
  have h1 : ∀ y ∈ Gd, ∀ u ∈ Finset.Icc (1 : ℤ) U,
      (if MixedQSlopeTests sh ε N
          (fun i => mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u (mv i) y x)
        then 0 else W y u) ≤
      ∑ τ ∈ qtIdx sh ε N, (if qtValid sh ε N τ then
        (if distZ ((u : ℝ) * (qtBeta P B₀ q P.natDegree ε N sh.g₀ mv x τ y : ℝ)) <
          ((Q : ℝ) ^ 40)⁻¹ then W y u else 0) else 0) := by
    intro y _ u _
    refine (qt_fail_le sh ε N _ (W y u) (hW y u) hQ1).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [qt_phase_eq P hP1 B₀ hB q hq ng hng cs ε N mv x τ y u]
    by_cases hv : qtValid sh ε N τ
    · simp only [hv, true_and, ite_true]; rfl
    · simp only [hv, false_and, ite_false]
  refine (Finset.sum_le_sum fun y hy => Finset.sum_le_sum (h1 y hy)).trans ?_
  have h2 : ∀ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U, ∑ τ ∈ qtIdx sh ε N,
      (if qtValid sh ε N τ then
        (if distZ ((u : ℝ) * (qtBeta P B₀ q P.natDegree ε N sh.g₀ mv x τ y : ℝ)) <
          ((Q : ℝ) ^ 40)⁻¹ then W y u else 0) else 0) =
      ∑ τ ∈ qtIdx sh ε N, ∑ u ∈ Finset.Icc (1 : ℤ) U,
      (if qtValid sh ε N τ then
        (if distZ ((u : ℝ) * (qtBeta P B₀ q P.natDegree ε N sh.g₀ mv x τ y : ℝ)) <
          ((Q : ℝ) ^ 40)⁻¹ then W y u else 0) else 0) := fun y _ => Finset.sum_comm
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_le_sum fun τ hτ => ?_
  by_cases hv : qtValid sh ε N τ
  · simp only [hv, ite_true]
    rw [ite_eq_left (show qtValid (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N τ from hv)]
    have hτH : τ.2.1 ≤ mixedQH1 q P.natDegree ε N := by
      unfold qtIdx at hτ
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_Icc] at hτ
      rcases hτ.2 with h | h
      · exact h.1.2
      · exact h.1.2
    exact qt_test_mass hA1 hAη Gd _
      (fun y _ => qt_beta_Mb P B₀ hB hP1 hε hsc sh.g₀ mv x τ hτH y) W hW hmean
  · rw [ite_eq_right (show ¬ qtValid (mixedQShapeOf P.natDegree hP1 q hq ng hng cs) ε N τ from hv)]
    simp [hv]

end GelfondSarnak.LocalLaws
