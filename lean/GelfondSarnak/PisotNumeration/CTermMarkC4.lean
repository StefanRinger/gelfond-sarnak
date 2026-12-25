import GelfondSarnak.PisotNumeration.CTermMarkC3

/-!
# Separated trials at the high levels

Paper, Lemma `c:marker-failure` (3), proof.  At levels `h ≈ log_β(X^s/H)` the phases
`λ_F(P(n) + b)/c` vary slowly (`|λ_F| X^{s−1} ≪ H/X`), and the first derivative test replaces
Weyl's inequality: the number of `X ≤ n < 2X` whose input fails `T` box trials at the
`G`-separated levels `h₀ + Gi` is `≤ q^T(X + 1) + 3^T C β^{h₀+GT}/X^{s−1}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cterm_card_Ico_le {X : ℝ} (hX : 1 ≤ X) :
    (((Ico ⌈X⌉₊ ⌈2 * X⌉₊).card : ℕ) : ℝ) ≤ X + 1 := by
  rw [Nat.card_Ico]
  have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have h2 : (⌈2 * X⌉₊ : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : ⌈X⌉₊ ≤ ⌈2 * X⌉₊ := Nat.ceil_le_ceil (by linarith)
  rw [Nat.cast_sub h3]
  linarith

/-- Paper: c:marker-failure (3), proof. The high trial count. -/
theorem cterm_high_count (hβ : 1 < β) {P : Polynomial ℚ} (hPI : IntegerValued P)
    (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) {c : ℝ} (hc : 0 < c) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (p : Fin (dimP β) → ℝ) :
    ∃ (G0 : ℕ) (q C M' X1 : ℝ), 1 ≤ G0 ∧ 0 ≤ q ∧ q < 1 ∧ 0 < C ∧ 0 < M' ∧ 1 ≤ X1 ∧
      ∀ G, G0 ≤ G → ∀ X : ℝ, X1 ≤ X → ∀ h0 T : ℕ,
        M' * X ^ (P.natDegree - 1) * (β ^ h0)⁻¹ ≤ 1 / 2 → ∀ b : ℤ,
        ((((Ico ⌈X⌉₊ ⌈2 * X⌉₊).filter fun n => ∀ i : Fin T, ¬ ∀ k,
            dZ (ctermY β (((intEval P n + b : ℤ) : ℝ) / c) (ctermLev h0 G i) k - p k) < ε).card :
              ℕ) : ℝ) ≤
          q ^ T * (X + 1) + 3 ^ T * (C * β ^ (h0 + G * T) / X ^ (P.natDegree - 1)) := by
  obtain ⟨m, hm⟩ := cterm_exists_m (d := dimP β) hε hε2
  obtain ⟨G0, μ, Mx, hG1, hμ, hMx, hlam⟩ := cterm_lam_bounds (β := β) hβ m
  obtain ⟨X1, k1, k2, hX1, hk1, hk2, hKL⟩ := cterm_poly_KL P hdeg hlc
  set s1 := P.natDegree - 1
  refine ⟨G0, ctermQ (dimP β) m ε, 2 * c / (μ * k1), 2 * Mx * k2 / c + 1, X1, hG1,
    cterm_Q_nonneg _ _ _, hm, by positivity, by positivity, hX1,
    fun G hGG X hX h0 T hhi b => ?_⟩
  have hX0 : 0 < X := by linarith
  have hβ0 : 0 < β := by linarith
  have hinv0 : 0 < (β ^ h0)⁻¹ := inv_pos.2 (pow_pos hβ0 h0)
  have hXs : 0 < X ^ s1 := pow_pos hX0 _
  have hpow : 0 < β ^ (h0 + G * T) := pow_pos hβ0 _
  set E : ℝ := 2 * c / (μ * k1) * β ^ (h0 + G * T) / X ^ s1 with hE
  have hE0 : 0 ≤ E := by positivity
  have hcount := cterm_trial_count (Ico ⌈X⌉₊ ⌈2 * X⌉₊) (fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun n => (((intEval P n + b : ℤ) : ℝ) / c)) m hε hε2 p
    (ctermLev h0 G (T := T)) E hE0 ?_
  · simp only [sum_const, nsmul_eq_mul, mul_one] at hcount
    refine hcount.trans ?_
    have hq := cterm_Q_nonneg (dimP β) m ε
    have := mul_le_mul_of_nonneg_left (cterm_card_Ico_le (hX1.trans hX)) (pow_nonneg hq T)
    rw [hE]
    have e1 : 2 * c / (μ * k1) * β ^ (h0 + G * T) / X ^ s1 =
        2 * c / (μ * k1) * β ^ (h0 + G * T) / X ^ s1 := rfl
    linarith
  intro F hF hF0
  obtain ⟨hl1, hl2⟩ := hlam G hGG h0 T F hF hF0
  set lam := ctermLam β (ctermLev h0 G) F with hlam_def
  set θ := lam / c with hθ
  have hθabs : |θ| = |lam| / c := by rw [hθ, abs_div, abs_of_pos hc]
  have hsum : ∑ n ∈ Ico ⌈X⌉₊ ⌈2 * X⌉₊, ((1 : ℝ) : ℂ) *
      e ((((intEval P n + b : ℤ) : ℝ) / c) * lam) =
      ∑ n ∈ Ico ⌈X⌉₊ ⌈2 * X⌉₊, e (θ * ((ctermPR P).eval (n : ℝ) + b)) := by
    refine sum_congr rfl fun n _ => ?_
    rw [Complex.ofReal_one, one_mul, cterm_input_eq hPI]
    congr 1; rw [hθ]; ring
  rw [hsum]
  have hlo : μ / 2 * (β ^ (h0 + G * T))⁻¹ / c ≤ |θ| := by
    rw [hθabs]; exact div_le_div_of_nonneg_right hl1 hc.le
  have hlo0 : 0 < μ / 2 * (β ^ (h0 + G * T))⁻¹ / c := by
    have := inv_pos.2 hpow
    positivity
  have hθ0 : θ ≠ 0 := fun h => by rw [h, abs_zero] at hlo; linarith
  have hθup : |θ| ≤ 2 * Mx / c * (β ^ h0)⁻¹ := by
    rw [hθabs, div_le_iff₀ hc]
    calc |lam| ≤ 2 * Mx * (β ^ h0)⁻¹ := hl2
      _ = 2 * Mx / c * (β ^ h0)⁻¹ * c := by field_simp
  have hup : |θ| * k2 * X ^ s1 ≤ 1 / 2 := by
    refine le_trans ?_ hhi
    calc |θ| * k2 * X ^ s1 ≤ 2 * Mx / c * (β ^ h0)⁻¹ * k2 * X ^ s1 := by
          gcongr
      _ = 2 * Mx * k2 / c * X ^ s1 * (β ^ h0)⁻¹ := by ring
      _ ≤ (2 * Mx * k2 / c + 1) * X ^ s1 * (β ^ h0)⁻¹ := by
          have : 0 ≤ X ^ s1 * (β ^ h0)⁻¹ := by positivity
          nlinarith
  refine (hKL X hX θ hθ0 hup b).trans ?_
  have hden : μ / 2 * (β ^ (h0 + G * T))⁻¹ / c * k1 * X ^ s1 ≤ |θ| * k1 * X ^ s1 := by
    gcongr
  have hpos : 0 < μ / 2 * (β ^ (h0 + G * T))⁻¹ / c * k1 * X ^ s1 := by positivity
  calc 1 / (|θ| * k1 * X ^ s1) ≤ 1 / (μ / 2 * (β ^ (h0 + G * T))⁻¹ / c * k1 * X ^ s1) :=
        one_div_le_one_div_of_le hpos hden
    _ = E := by
        rw [hE]
        field_simp

end GelfondSarnak.PisotNumeration
