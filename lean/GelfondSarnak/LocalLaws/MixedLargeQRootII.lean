import GelfondSarnak.LocalLaws.MixedLargeQSRoot
import GelfondSarnak.LocalLaws.MixedLargeQSDefs
import GelfondSarnak.PisotNumeration.CSmp2MStage
import GelfondSarnak.PisotNumeration.CSmp3RootII

/-!
# Mixed character bounds, case Q: the root tests, Type II

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Root tests at all
upper windows", case Q, Type II: "In Type II the leading coefficient in `m_g` is now
`A R_0^s(l/T_* + 1_{i=g} λ_i)`. Its absolute value after the same nonzero multipliers is between
`N^{-0.27}` and `N^{-0.16}`. The Fourier means obey the same estimate. In each case the arc
discrepancy in `m_g` is `O(N^{-10υ})` by the Fejér estimate. The forbidden arc has length
`2N^{-1/2}`. The number of tests is `O(N^{3υ})` because the number of windows is bounded
independently of `X`. The pair exclusions thus cost `O(N^{-7υ})` in total."

Here the reference group is `g = 2` (index `1`), `ξ = 1/T_*`, and the upper labels are an
arbitrary finite family of at most `nL` vectors `w_b` with `R_0^s |k · w_b| ≤ N^{-6/10}` for
`|k| ≤ N^υ` (the paper's `R_0^s |λ_i| ≪ N^{-0.65}`).

* `mixedQ_typeII_coef_sizes`: the size estimate replacing the Diophantine input of case Z. The
  leading coefficient in `m_2`, `A_0 (y + l R_0^s/T_*)` with `|y| ≤ N^{-6/10}` and
  `1 ≤ |l| ≤ N^υ`, has absolute value in `[N^{-1/3}, N^{-1/7}]` for large `N`
  (`R_0^s/T_* = Q^{-e'}`, `N^{1/5} ≤ Q^{e'} ≤ Q N^{1/4}`, by `mixedQ_R0s_div_Tstar`).
* `mixedQ_typeII_expr`: the root expression as a monomial in the varied multiplier `m_2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Parameters Filter

/-- Paper: `cllt:jointroot`, case Q, Type II, the sizes: for `|y| ≤ N^{-6/10}` (the upper
perturbation `R_0^s λ_i`, present only for `i = g`) and `1 ≤ |l| ≤ N^υ`, `υ ≤ 1/100`, the
leading coefficient `A_0 (y + l R_0^s/T_*)` in `m_g` has absolute value between `N^{-1/3}` and
`N^{-1/7}`, provided `N` is large in the sense of the three numerical hypotheses
(`2 A_0^{-1} N^{-1/3} ≤ N^{-26/100}`, `2 A_0 N^{-19/100} ≤ N^{-1/7}`, `2 ≤ N^{34/100}`). -/
theorem mixedQ_typeII_coef_sizes {q s : ℕ} (hq : 2 ≤ q) {ε N υ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (hυ : υ ≤ 1 / 100) (h : MixedQScaleOK q ε N) {A₀ : ℝ} (hA₀ : 0 < A₀)
    (hlo : 2 / A₀ * N ^ (-(1 / 3 : ℝ)) ≤ N ^ (-(26 / 100 : ℝ)))
    (hhi : 2 * A₀ * N ^ (-(19 / 100 : ℝ)) ≤ N ^ (-(1 / 7 : ℝ)))
    (h34 : 2 ≤ N ^ (34 / 100 : ℝ))
    {y : ℝ} (hy : |y| ≤ N ^ (-(6 / 10 : ℝ))) {ℓ : ℤ} (hℓ0 : ℓ ≠ 0) (hℓ : |(ℓ : ℝ)| ≤ N ^ υ) :
    N ^ (-(1 / 3 : ℝ)) ≤
        |A₀ * (y + (ℓ : ℝ) * ((mixedQR0 q s ε N : ℝ) ^ s / (mixedQTstar q s ε N : ℝ)))| ∧
      |A₀ * (y + (ℓ : ℝ) * ((mixedQR0 q s ε N : ℝ) ^ s / (mixedQTstar q s ε N : ℝ)))| ≤
        N ^ (-(1 / 7 : ℝ)) := by
  obtain ⟨he, hElo, hEhi⟩ := mixedQ_R0s_div_Tstar (s := s) hε h
  rw [he]
  set Q : ℝ := ((mixedQRadix q ε N : ℕ) : ℝ) with hQdef
  set E : ℝ := Q ^ mixedQRootExp q s ε N with hE
  have hN1 : 1 < N := h.N_gt
  have hN0 : 0 < N := by linarith
  have hQ1 : 1 < Q := h.Q_gt
  have hE0 : 0 < E := pow_pos (by linarith) _
  have hQle := mixedQ_radix_le hq hε hN1.le
  rw [← hQdef] at hQle
  have hEN : E ≤ N ^ (26 / 100 : ℝ) := by
    calc E ≤ Q * N ^ (1 / 4 : ℝ) := hEhi
      _ ≤ N ^ ε * N ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hQle (by positivity)
      _ = N ^ (ε + 1 / 4) := by rw [Real.rpow_add hN0]
      _ ≤ N ^ (26 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
  have hℓ1 : (1 : ℝ) ≤ |(ℓ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hℓ0
  have hr0 : 0 < E⁻¹ := inv_pos.mpr hE0
  have hr_lo : N ^ (-(26 / 100 : ℝ)) ≤ E⁻¹ := by
    rw [Real.rpow_neg hN0.le]; exact inv_anti₀ hE0 hEN
  have hr_hi : E⁻¹ ≤ N ^ (-(1 / 5 : ℝ)) := by
    rw [Real.rpow_neg hN0.le]; exact inv_anti₀ (by positivity) hElo
  have habsℓr : |(ℓ : ℝ) * E⁻¹| = |(ℓ : ℝ)| * E⁻¹ := by rw [abs_mul, abs_of_pos hr0]
  have hA : |A₀ * (y + (ℓ : ℝ) * E⁻¹)| = A₀ * |y + (ℓ : ℝ) * E⁻¹| := by
    rw [abs_mul, abs_of_pos hA₀]
  rw [hA]
  constructor
  · -- `|y + l r| ≥ |l| r − |y| ≥ N^{-26/100} − N^{-26/100}/2`
    have h6 : N ^ (-(6 / 10 : ℝ)) ≤ N ^ (-(26 / 100 : ℝ)) / 2 := by
      have e : N ^ (-(6 / 10 : ℝ)) = N ^ (-(26 / 100 : ℝ)) * N ^ (-(34 / 100 : ℝ)) := by
        rw [← Real.rpow_add hN0]; norm_num
      have h34' : N ^ (-(34 / 100 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg hN0.le, inv_le_comm₀ (by positivity) (by norm_num)]
        rw [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
        exact h34
      rw [e]
      have hp : 0 < N ^ (-(26 / 100 : ℝ)) := by positivity
      nlinarith
    have hlow : N ^ (-(26 / 100 : ℝ)) / 2 ≤ |y + (ℓ : ℝ) * E⁻¹| := by
      have h1 : |(ℓ : ℝ) * E⁻¹| - |y| ≤ |y + (ℓ : ℝ) * E⁻¹| := by
        have := abs_sub_abs_le_abs_sub ((ℓ : ℝ) * E⁻¹) (-y)
        rwa [abs_neg, sub_neg_eq_add, add_comm] at this
      have h2 : E⁻¹ ≤ |(ℓ : ℝ)| * E⁻¹ := le_mul_of_one_le_left hr0.le hℓ1
      rw [habsℓr] at h1
      linarith
    have h3 : N ^ (-(1 / 3 : ℝ)) ≤ A₀ * (N ^ (-(26 / 100 : ℝ)) / 2) := by
      have h4 := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ A₀ / 2)
      have e : A₀ / 2 * (2 / A₀ * N ^ (-(1 / 3 : ℝ))) = N ^ (-(1 / 3 : ℝ)) := by
        field_simp
      have e2 : A₀ / 2 * N ^ (-(26 / 100 : ℝ)) = A₀ * (N ^ (-(26 / 100 : ℝ)) / 2) := by ring
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left hlow hA₀.le)
  · -- `|y + l r| ≤ N^{-6/10} + N^υ N^{-1/5} ≤ 2 N^{-19/100}`
    have hup : |y + (ℓ : ℝ) * E⁻¹| ≤ 2 * N ^ (-(19 / 100 : ℝ)) := by
      have h1 : |y + (ℓ : ℝ) * E⁻¹| ≤ |y| + |(ℓ : ℝ)| * E⁻¹ := by
        rw [← habsℓr]; exact abs_add_le _ _
      have h2 : |(ℓ : ℝ)| * E⁻¹ ≤ N ^ υ * N ^ (-(1 / 5 : ℝ)) :=
        mul_le_mul hℓ hr_hi hr0.le (by positivity)
      have h3 : N ^ υ * N ^ (-(1 / 5 : ℝ)) ≤ N ^ (-(19 / 100 : ℝ)) := by
        rw [← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      have h4 : N ^ (-(6 / 10 : ℝ)) ≤ N ^ (-(19 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
      linarith
    calc A₀ * |y + (ℓ : ℝ) * E⁻¹| ≤ A₀ * (2 * N ^ (-(19 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left hup hA₀.le
      _ = 2 * A₀ * N ^ (-(19 / 100 : ℝ)) := by ring
      _ ≤ N ^ (-(1 / 7 : ℝ)) := hhi

/-- Paper: `cllt:jointroot`, case Q, Type II: the root expression
`R_0^s (k · (A_0 m_i^s w) + l A_0 m_2^s/T_*)` is `A_0 m_i^s (R_0^s k·w) + A_0 l (R_0^s/T_*) m_2^s`.
-/
theorem mixedQ_typeII_expr (R0 A₀ mi m Ts : ℝ) (s : ℕ) (k : Fin 2 → ℤ) (v : Fin 2 → ℝ)
    (ℓ : Fin 1 → ℤ) :
    R0 ^ s * (cupRow k (fun j => A₀ * mi ^ s * v j) +
        cupRow ℓ (fun _ : Fin 1 => A₀ * m ^ s / Ts)) =
      A₀ * mi ^ s * (R0 ^ s * cupRow k v) + A₀ * ((ℓ 0 : ℝ) * (R0 ^ s / Ts)) * m ^ s := by
  simp only [cupRow, Fin.sum_univ_two, Fin.sum_univ_one]
  ring

theorem mixedQ_csmp2Mult_zero (Bm : ℤ) (n₁ n₂ : ℕ) : csmp2Mult Bm (n₁, n₂) 0 = Bm + n₁ := by
  simp [csmp2Mult]

theorem mixedQ_csmp2Mult_one (Bm : ℤ) (n₁ n₂ : ℕ) : csmp2Mult Bm (n₁, n₂) 1 = Bm + n₂ := by
  simp [csmp2Mult]

end GelfondSarnak.LocalLaws
