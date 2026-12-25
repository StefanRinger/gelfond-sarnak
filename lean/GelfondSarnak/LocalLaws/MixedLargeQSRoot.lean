import GelfondSarnak.LocalLaws.MixedLargeQSDefs
import GelfondSarnak.Geometry.UpperWeyl

/-!
# Mixed character bounds, case Q: the root tests, Type I

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Root tests at all
upper windows", case Q: "`R_0^s/T_* = 1/R` (`s = 1`), `1/[1/5]^+` (`s ≥ 2`),
`R_0^s|λ_i| ≪ N^{-0.65}`. … Thus in Type I the expression has absolute value between `N^{-0.27}` and
`N^{-0.18}` for large `N`."

* `mixedQ_pow_exp_bounds`: `N^a ≤ [a]^+ = Q^{⌈a log_Q N⌉} ≤ Q N^a`;
* `mixedQRootExp`, `mixedQ_R0s_div_Tstar`: `R_0^s / T_* = Q^{-e'}` with `e' = ⌈(1/4) log_Q N⌉`
  (`s = 1`) or `⌈(1/5) log_Q N⌉` (`s ≥ 2`), and `N^{1/5} ≤ Q^{e'} ≤ Q N^{1/4}`;
* `mixedQ_root_of_sizes`: the root test `CUpRootTest` from the size estimates (the expression
  has absolute value `< 1/2`, so its distance to `ℤ` is its absolute value);
* `mixedQ_root_typeI`: the Type I root test for a label whose upper scale satisfies
  `R_0^s |C λ| ≤ N^{-6/10}` at all `|k| ≤ N^υ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration

/-- `N^a ≤ Q^{⌈a log_Q N⌉} ≤ Q N^a`. -/
theorem mixedQ_pow_exp_bounds {q : ℕ} {ε N a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (h : MixedQScaleOK q ε N) :
    N ^ a ≤ (mixedQRadix q ε N : ℝ) ^ mixedQExp q ε N a ∧
      (mixedQRadix q ε N : ℝ) ^ mixedQExp q ε N a ≤ (mixedQRadix q ε N : ℝ) * N ^ a := by
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  have hQ1 : 1 < Q := h.Q_gt
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < N := by linarith [h.N_gt]
  have hlt := mixedQ_exp_lt hε ha h
  rw [← hQdef] at hlt
  have hge : a * Real.logb Q N ≤ (mixedQExp q ε N a : ℝ) := Nat.le_ceil _
  have hNa : N ^ a = Q ^ (a * Real.logb Q N) := by
    rw [mul_comm a, Real.rpow_mul hQ0.le, Real.rpow_logb hQ0 hQ1.ne' hN0]
  rw [← Real.rpow_natCast]
  constructor
  · rw [hNa]; exact Real.rpow_le_rpow_of_exponent_le hQ1.le hge
  · calc Q ^ (mixedQExp q ε N a : ℝ) ≤ Q ^ (a * Real.logb Q N + 1) :=
          Real.rpow_le_rpow_of_exponent_le hQ1.le hlt.le
      _ = Q * N ^ a := by rw [Real.rpow_add hQ0, Real.rpow_one, hNa, mul_comm]

/-- The exponent `e'` with `R_0^s / T_* = Q^{-e'}`. -/
def mixedQRootExp (q s : ℕ) (ε N : ℝ) : ℕ :=
  if s = 1 then mixedQExp q ε N (1 / 4) else mixedQExp q ε N (1 / 5)

/-- `R_0^s / T_* = Q^{-e'}` and `N^{1/5} ≤ Q^{e'} ≤ Q N^{1/4}`. -/
theorem mixedQ_R0s_div_Tstar {q s : ℕ} {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK q ε N) :
    ((mixedQR0 q s ε N : ℝ) ^ s / (mixedQTstar q s ε N : ℝ) =
      ((mixedQRadix q ε N : ℝ) ^ mixedQRootExp q s ε N)⁻¹) ∧
    N ^ (1 / 5 : ℝ) ≤ (mixedQRadix q ε N : ℝ) ^ mixedQRootExp q s ε N ∧
    (mixedQRadix q ε N : ℝ) ^ mixedQRootExp q s ε N ≤
      (mixedQRadix q ε N : ℝ) * N ^ (1 / 4 : ℝ) := by
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  have hQ1 : 1 < Q := h.Q_gt
  have hQ0 : 0 < Q := by linarith
  have hN1 : 1 ≤ N := h.N_gt.le
  have h14 := mixedQ_pow_exp_bounds hε (by norm_num : (0 : ℝ) < 1 / 4) h
  have h15 := mixedQ_pow_exp_bounds hε (by norm_num : (0 : ℝ) < 1 / 5) h
  rw [← hQdef] at h14 h15
  have hN45 : N ^ (1 / 5 : ℝ) ≤ N ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  by_cases hs : s = 1
  · subst hs
    simp only [mixedQRootExp, mixedQR0, mixedQTstar, mixedQHstar, if_true]
    refine ⟨?_, hN45.trans h14.1, h14.2⟩
    push_cast
    rw [← hQdef]
    simp
  · simp only [mixedQRootExp, mixedQR0, mixedQTstar, mixedQHstar, if_neg hs]
    refine ⟨?_, h15.1, h15.2.trans (mul_le_mul_of_nonneg_left hN45 hQ0.le)⟩
    push_cast
    rw [← hQdef, ← pow_mul, pow_add, mul_comm (mixedQExp q ε N (3 / 4)) s]
    have hp : Q ^ (s * mixedQExp q ε N (3 / 4)) ≠ 0 := pow_ne_zero _ hQ0.ne'
    field_simp

/-- Paper: `cllt:jointroot`, the root test from the sizes: if `R_0^s |k·q_C| ≤ η₀` for all
`|k| ≤ N^υ`, and the reference term satisfies `N^{-1/2} + η₀ ≤ R_0^s |c|` and
`N^υ R_0^s |c| + η₀ ≤ 1/2`, then `‖R_0^s(k·q_C + l c)‖ ≥ N^{-1/2}` for `1 ≤ |l| ≤ N^υ`. -/
theorem mixedQ_root_of_sizes {d : ℕ} (s R₀ : ℕ) (N υ η₀ : ℝ) (qC : Fin d → ℝ) (c : ℝ)
    (hq : ∀ k : Fin d → ℤ, (∀ m, |(k m : ℝ)| ≤ N ^ υ) → (R₀ : ℝ) ^ s * |cupRow k qC| ≤ η₀)
    (hc1 : N ^ (-(1 / 2 : ℝ)) + η₀ ≤ (R₀ : ℝ) ^ s * |c|)
    (hc2 : N ^ υ * ((R₀ : ℝ) ^ s * |c|) + η₀ ≤ 1 / 2) :
    CUpRootTest s R₀ N υ qC (fun _ : Fin 1 => c) := by
  intro k hk ℓ hℓ hℓN
  have hℓ0 : ℓ 0 ≠ 0 := fun h0 => hℓ (funext fun m => by rw [Fin.fin_one_eq_zero m]; exact h0)
  have hℓ1 : (1 : ℝ) ≤ |(ℓ 0 : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hℓ0
  have hrow : cupRow ℓ (fun _ : Fin 1 => c) = (ℓ 0 : ℝ) * c := by simp [cupRow]
  rw [hrow]
  have hR0 : (0 : ℝ) ≤ (R₀ : ℝ) ^ s := by positivity
  have hA := hq k hk
  set x : ℝ := (R₀ : ℝ) ^ s * cupRow k qC
  set y : ℝ := (R₀ : ℝ) ^ s * ((ℓ 0 : ℝ) * c)
  have hxa : |x| ≤ η₀ := by
    simp only [x, abs_mul, abs_of_nonneg hR0]; exact hA
  have hyl : (R₀ : ℝ) ^ s * |c| ≤ |y| := by
    simp only [y, abs_mul, abs_of_nonneg hR0]
    have : |c| ≤ |(ℓ 0 : ℝ)| * |c| := le_mul_of_one_le_left (abs_nonneg _) hℓ1
    exact mul_le_mul_of_nonneg_left this hR0
  have hyu : |y| ≤ N ^ υ * ((R₀ : ℝ) ^ s * |c|) := by
    simp only [y, abs_mul, abs_of_nonneg hR0]
    calc (R₀ : ℝ) ^ s * (|(ℓ 0 : ℝ)| * |c|) ≤ (R₀ : ℝ) ^ s * (N ^ υ * |c|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hℓN 0) (abs_nonneg c)) hR0
      _ = N ^ υ * ((R₀ : ℝ) ^ s * |c|) := by ring
  have hsum : (R₀ : ℝ) ^ s * (cupRow k qC + (ℓ 0 : ℝ) * c) = x + y := by ring
  rw [hsum]
  have habs : |x + y| ≤ 1 / 2 := (abs_add_le _ _).trans (by linarith)
  rw [TestGeometry.circleNorm_eq_abs_of_abs_le_half habs]
  have : |y| - |x| ≤ |x + y| := by
    have := abs_sub_abs_le_abs_sub y (-x)
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    exact this
  linarith

/-- Paper: `cllt:jointroot`, case Q, Type I, the sizes: for the reference coefficient
`C ∈ [A₁, N^{1/1000}]` (`C = A m_1^s`) the term `R_0^s C/T_*` lies in
`[A₁ N^{-1/4-ε}, N^{1/1000 − 1/5}]`, so the size conditions of `mixedQ_root_of_sizes` hold with
`η₀ = N^{-6/10}` for large `N`. -/
theorem mixedQ_root_typeI_sizes {q s : ℕ} (hq : 2 ≤ q) {ε N υ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (hυ : υ ≤ 1 / 10) (h : MixedQScaleOK q ε N) {C A₁ : ℝ} (hA₁ : 0 < A₁)
    (hC1 : A₁ ≤ C) (hC2 : C ≤ N ^ (1 / 1000 : ℝ)) (hNA : 2 / A₁ ≤ N ^ (24 / 100 : ℝ))
    (hN4 : 4 ≤ N ^ (99 / 1000 : ℝ)) :
    N ^ (-(1 / 2 : ℝ)) + N ^ (-(6 / 10 : ℝ)) ≤
        (mixedQR0 q s ε N : ℝ) ^ s * |C / (mixedQTstar q s ε N : ℝ)| ∧
      N ^ υ * ((mixedQR0 q s ε N : ℝ) ^ s * |C / (mixedQTstar q s ε N : ℝ)|) +
        N ^ (-(6 / 10 : ℝ)) ≤ 1 / 2 := by
  obtain ⟨he, hlo, hhi⟩ := mixedQ_R0s_div_Tstar (s := s) hε h
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  set E : ℝ := Q ^ mixedQRootExp q s ε N with hE
  have hN1 : 1 < N := h.N_gt
  have hN0 : 0 < N := by linarith
  have hQ1 : 1 < Q := h.Q_gt
  have hQ0 : 0 < Q := by linarith
  have hE0 : 0 < E := by positivity
  have hC0 : 0 < C := lt_of_lt_of_le hA₁ hC1
  have hTs0 : (0 : ℝ) < (mixedQTstar q s ε N : ℝ) := by
    have : 0 < mixedQTstar q s ε N := by
      have hQn : 0 < mixedQRadix q ε N := by
        have : (0 : ℝ) < (mixedQRadix q ε N : ℝ) := hQ0
        exact_mod_cast this
      unfold mixedQTstar; exact pow_pos hQn _
    exact_mod_cast this
  have hval : (mixedQR0 q s ε N : ℝ) ^ s * |C / (mixedQTstar q s ε N : ℝ)| = C / E := by
    rw [abs_of_pos (div_pos hC0 hTs0), mul_div_assoc', mul_comm, mul_div_assoc, he, hE]
    rw [div_eq_mul_inv]
  rw [hval]
  have hQle := mixedQ_radix_le hq hε hN1.le
  rw [← hQdef] at hQle
  constructor
  · -- lower bound: `C/E ≥ A₁/(Q N^{1/4}) ≥ A₁ N^{-26/100} ≥ 2 N^{-1/2}`
    have h1 : A₁ * N ^ (-(26 / 100 : ℝ)) ≤ C / E := by
      rw [le_div_iff₀ hE0]
      have hEN : E ≤ N ^ (26 / 100 : ℝ) := by
        calc E ≤ Q * N ^ (1 / 4 : ℝ) := hhi
          _ ≤ N ^ ε * N ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hQle (by positivity)
          _ = N ^ (ε + 1 / 4) := by rw [Real.rpow_add hN0]
          _ ≤ N ^ (26 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      calc A₁ * N ^ (-(26 / 100 : ℝ)) * E ≤ A₁ * N ^ (-(26 / 100 : ℝ)) * N ^ (26 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left hEN (by positivity)
        _ = A₁ := by
            rw [mul_assoc, ← Real.rpow_add hN0]; norm_num
        _ ≤ C := hC1
    have h2 : N ^ (-(6 / 10 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
    have h3 : 2 * N ^ (-(1 / 2 : ℝ)) ≤ A₁ * N ^ (-(26 / 100 : ℝ)) := by
      have e : N ^ (-(1 / 2 : ℝ)) = N ^ (-(26 / 100 : ℝ)) * N ^ (-(24 / 100 : ℝ)) := by
        rw [← Real.rpow_add hN0]; norm_num
      rw [e]
      have hinv : N ^ (-(24 / 100 : ℝ)) ≤ A₁ / 2 := by
        rw [Real.rpow_neg hN0.le]
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        calc (A₁ / 2)⁻¹ = 2 / A₁ := by rw [inv_div]
          _ ≤ _ := hNA
      have hp : 0 < N ^ (-(26 / 100 : ℝ)) := by positivity
      nlinarith
    linarith
  · -- upper bound: `N^υ C/E ≤ N^{1/10 + 1/1000 − 1/5} ≤ 1/4`, `N^{-6/10} ≤ 1/4`
    have hE1 : N ^ (1 / 5 : ℝ) ≤ E := hlo
    have h1 : C / E ≤ N ^ (1 / 1000 : ℝ) / N ^ (1 / 5 : ℝ) :=
      div_le_div₀ (by positivity) hC2 (by positivity) hE1
    have h2 : N ^ υ * (N ^ (1 / 1000 : ℝ) / N ^ (1 / 5 : ℝ)) ≤ N ^ (-(99 / 1000 : ℝ)) := by
      rw [mul_div_assoc', ← Real.rpow_add hN0, ← Real.rpow_sub hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
    have h3 : N ^ (-(99 / 1000 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hN0.le]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
      exact hN4
    have h4 : N ^ (-(6 / 10 : ℝ)) ≤ N ^ (-(99 / 1000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
    have h5 : N ^ υ * (C / E) ≤ N ^ υ * (N ^ (1 / 1000 : ℝ) / N ^ (1 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith

end GelfondSarnak.LocalLaws
