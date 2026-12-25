module

public import GelfondSarnak.Parameters.PowerBudgets

@[expose] public section

/-! # Small positive radii and child-exponent margins -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Filter Targets

/-- Paper: `b:sp-step`, every negative power is eventually below any fixed positive radius. -/
theorem eventually_rpow_neg_le {power bound : ℝ} (hpower : 0 < power) (hbound : 0 < bound) :
    ∀ᶠ N : ℝ in atTop, N ^ (-power) ≤ bound := by
  filter_upwards [eventually_constant_le_rpow hpower bound⁻¹, eventually_ge_atTop (1 : ℝ)]
    with N hpowerBound hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  rw [Real.rpow_neg hNpos.le, ← one_div]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hNpos power)).2
  have hh := mul_le_mul_of_nonneg_left hpowerBound hbound.le
  simpa only [mul_inv_cancel₀ hbound.ne'] using hh

/-- Paper: `b:window-tree`, the exact node contraction is at most `κν/1000`. -/
theorem nodeGamma_le_kappa_nu {kappa nu : ℝ} (hκ : 0 ≤ kappa) (hν : 0 ≤ nu) (m k : ℕ) :
    nodeGamma kappa nu m k ≤ kappa * nu / 1000 := by
  unfold nodeGamma
  apply div_le_div_of_nonneg_left (mul_nonneg hκ hν) (by norm_num)
  have hR : (0 : ℝ) ≤ Recurrence.returnExponent m k := Nat.cast_nonneg _
  linarith

/-- Paper: `b:window-tree`, the actual parent-to-child scale relation gives the numerical margin
used by all Fourier tests. -/
theorem child_exponent_small {s : ℕ} (hs : 1 ≤ s) {kappa nu tau : ℝ}
    (hκ : 0 < kappa) (hν : 0 < nu) (m k : ℕ)
    (htau : tau ≤ nextNu s (nodeGamma kappa nu m k)) :
    tau ≤ kappa * nu / 1000000 := by
  have hgamma := nodeGamma_pos hκ hν m k
  have hnext := nextNu_le hs hgamma.le
  have hbound := nodeGamma_le_kappa_nu hκ.le hν.le m k
  have hdiv := div_le_div_of_nonneg_right hbound (by norm_num : (0 : ℝ) ≤ 1000)
  apply htau.trans (hnext.trans _)
  convert hdiv using 1
  ring

end GelfondSarnak.Parameters
