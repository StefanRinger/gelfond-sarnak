import GelfondSarnak.LocalLaws.MixedLargeQSTypeIE

/-!
# Mixed character bounds, case Q, Type I: the error in `Y`

Paper, Appendix `pisot-laws.tex`, proof of `cllt:jointlarge`, case Q, Type I: with
`N = Y^{ζ₁}`, `N^ε/q ≤ Q ≤ N^ε`, `n_Z ≤ 2 L_*/ε + 1` and `12 ζ₁ ε ≤ κ'`, the error of
`mixedQ_typeI_long` is `O(Y^{-c})` for `c = min(ζ₁ ε, κ'/2, …)`.

* `mixedQ_nZ_le`: `n_Z ≤ 2 L_*/ε + 1`;
* `mixedQ_typeI_errY`: the error bound.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- `n_Z ≤ J_top ≤ 2 L_*/ε + 1`. -/
theorem mixedQ_nZ_le {q s : ℕ} {ε N Lstar : ℝ} (hε : 0 < ε) (hL : 0 ≤ Lstar)
    (hsc : MixedQScaleOK q ε N) : (mixedQnZ q s Lstar ε N : ℝ) ≤ 2 * Lstar / ε + 1 := by
  have h1 : (mixedQnZ q s Lstar ε N : ℝ) ≤ mixedQJtop q Lstar ε N := by
    exact_mod_cast Nat.sub_le _ _
  have hlog0 : 0 ≤ Real.logb (mixedQRadix q ε N : ℝ) N :=
    Real.logb_nonneg hsc.Q_gt hsc.N_gt.le
  have h2 : (mixedQJtop q Lstar ε N : ℝ) < Lstar * Real.logb (mixedQRadix q ε N : ℝ) N + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hL hlog0)
  have h3 : Lstar * Real.logb (mixedQRadix q ε N : ℝ) N ≤ Lstar * (2 / ε) :=
    mul_le_mul_of_nonneg_left hsc.logb_le hL
  have e : Lstar * (2 / ε) = 2 * Lstar / ε := by ring
  linarith

/-- Paper: proof of `cllt:jointlarge`, case Q, Type I: the error of a long box in `Y`. -/
theorem mixedQ_typeI_errY {N Y Q ζ ε κ' cerr Ctr Bn CA1 C As T4 nZ : ℝ} {q : ℕ} (s : ℝ)
    (hY : 1 ≤ Y) (hNY : N = Y ^ ζ) (hζ : 0 < ζ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 ≤ q)
    (hQlo : N ^ ε / q ≤ Q) (hQhi : Q ≤ N ^ ε) (hnZ0 : 0 ≤ nZ) (hnZ : nZ ≤ Bn)
    (hCA : 0 ≤ CA1) (hCtr : 0 ≤ Ctr) (hκ : 12 * (ζ * ε) ≤ κ') (hc1 : cerr ≤ ζ * ε)
    (hc2 : cerr ≤ κ' / 2) (hAs : s + 5 ≤ As) (hT4 : T4 ≤ C * Y ^ (-(1 / 2 : ℝ)))
    (hc3 : cerr ≤ 1 / 2) (hC : 0 ≤ C) :
    Ctr * N ^ (-2 : ℝ) + 4 * nZ * CA1 * ((Q ^ 4)⁻¹ + 2 * Q ^ 6 * Y ^ (-κ')) +
        12 * Q * N ^ (s + 3) * N ^ (-As) + T4 + 1 / Y ≤
      (Ctr + 4 * Bn * CA1 * ((q : ℝ) ^ 4 + 2) + 12 + C + 1) * Y ^ (-cerr) := by
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hNY]; exact Real.one_le_rpow hY hζ.le
  have hN0 : 0 < N := by linarith
  have hpow : ∀ a : ℝ, N ^ a = Y ^ (ζ * a) := fun a => by
    rw [hNY, ← Real.rpow_mul hY0.le]
  have hYc : ∀ x : ℝ, cerr ≤ x → Y ^ (-x) ≤ Y ^ (-cerr) := fun x hx =>
    csmp4_rpow_le_rpow_neg hY hx
  have hζε : ζ * ε ≤ ζ := mul_le_of_le_one_right hζ.le hε1
  have hζε0 : 0 ≤ ζ * ε := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hNε : 0 < N ^ ε := by positivity
  have hQ0 : 0 < Q := lt_of_lt_of_le (div_pos hNε hq0) hQlo
  have hYcp : 0 ≤ Y ^ (-cerr) := by positivity
  -- the five terms
  have t1 : N ^ (-2 : ℝ) ≤ Y ^ (-cerr) := by
    rw [hpow, show ζ * (-2) = -(2 * ζ) by ring]; exact hYc _ (by linarith)
  have t2 : (Q ^ 4)⁻¹ ≤ (q : ℝ) ^ 4 * Y ^ (-cerr) := by
    have h1 : (Q ^ 4)⁻¹ ≤ ((N ^ ε / q) ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hQlo 4)
    have e : ((N ^ ε / q) ^ 4)⁻¹ = (q : ℝ) ^ 4 * Y ^ (-(4 * (ζ * ε))) := by
      have e1 : (N ^ ε) ^ 4 = Y ^ (4 * (ζ * ε)) := by
        rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; ring_nf
      rw [div_pow, e1, Real.rpow_neg hY0.le]
      field_simp
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hYc _ (by linarith)) (by positivity))
  have t3 : Q ^ 6 * Y ^ (-κ') ≤ Y ^ (-cerr) := by
    have h1 : Q ^ 6 ≤ Y ^ (6 * (ζ * ε)) := by
      calc Q ^ 6 ≤ (N ^ ε) ^ 6 := pow_le_pow_left₀ hQ0.le hQhi 6
        _ = Y ^ (6 * (ζ * ε)) := by
            rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; ring_nf
    have h2 : Y ^ (6 * (ζ * ε)) * Y ^ (-κ') = Y ^ (-(κ' - 6 * (ζ * ε))) := by
      rw [← Real.rpow_add hY0]; ring_nf
    calc Q ^ 6 * Y ^ (-κ') ≤ Y ^ (6 * (ζ * ε)) * Y ^ (-κ') :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Y ^ (-(κ' - 6 * (ζ * ε))) := h2
      _ ≤ Y ^ (-cerr) := hYc _ (by linarith)
  have t4 : 12 * Q * N ^ (s + 3) * N ^ (-As) ≤ 12 * Y ^ (-cerr) := by
    have hNεN : N ^ ε ≤ N := by
      calc N ^ ε ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hε1
        _ = N := Real.rpow_one N
    have e : N * N ^ (s + 3) * N ^ (-As) = N ^ (1 + (s + 3) + -As) := by
      rw [Real.rpow_add hN0 (1 + (s + 3)) (-As), Real.rpow_add hN0 1 (s + 3), Real.rpow_one]
    have h1 : N ^ (1 + (s + 3) + -As) ≤ N ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : N ^ (-1 : ℝ) ≤ Y ^ (-cerr) := by
      rw [hpow, show ζ * (-1) = -ζ by ring]; exact hYc _ (by linarith)
    have h3 : Q * N ^ (s + 3) * N ^ (-As) ≤ N * N ^ (s + 3) * N ^ (-As) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (hQhi.trans hNεN) (by positivity)
    calc 12 * Q * N ^ (s + 3) * N ^ (-As) = 12 * (Q * N ^ (s + 3) * N ^ (-As)) := by ring
      _ ≤ 12 * Y ^ (-cerr) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [e] at h3; exact h3.trans (h1.trans h2)
  have t5 : 1 / Y ≤ Y ^ (-cerr) := by
    rw [one_div, ← Real.rpow_neg_one]; exact hYc _ (by linarith)
  have t6 : T4 ≤ C * Y ^ (-cerr) :=
    hT4.trans (mul_le_mul_of_nonneg_left (hYc _ hc3) hC)
  have t7 : 4 * nZ * CA1 * ((Q ^ 4)⁻¹ + 2 * Q ^ 6 * Y ^ (-κ')) ≤
      4 * Bn * CA1 * (((q : ℝ) ^ 4 + 2) * Y ^ (-cerr)) := by
    have h1 : (Q ^ 4)⁻¹ + 2 * Q ^ 6 * Y ^ (-κ') ≤ ((q : ℝ) ^ 4 + 2) * Y ^ (-cerr) := by
      have : 2 * Q ^ 6 * Y ^ (-κ') = 2 * (Q ^ 6 * Y ^ (-κ')) := by ring
      rw [this]; nlinarith
    have h0 : 0 ≤ (Q ^ 4)⁻¹ + 2 * Q ^ 6 * Y ^ (-κ') := by positivity
    have h2 : 4 * nZ * CA1 ≤ 4 * Bn * CA1 := by nlinarith
    exact mul_le_mul h2 h1 h0 (by nlinarith)
  have t1' : Ctr * N ^ (-2 : ℝ) ≤ Ctr * Y ^ (-cerr) := mul_le_mul_of_nonneg_left t1 hCtr
  nlinarith

end GelfondSarnak.LocalLaws
