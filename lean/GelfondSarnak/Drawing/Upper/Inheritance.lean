module

public import GelfondSarnak.Drawing.Upper.LeafDiscrepancy
public import GelfondSarnak.Parameters.FinalTreeValues

@[expose] public section

/-! # Exact conversion of the inherited logarithmic scale to the leaf radix -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Polynomial Filter Classical Targets Parameters

/-- Paper: b:sp-inherit. A logarithmic exponent converts exactly, including its fractional factors.
-/
theorem rpow_logarithmic_power {N Q : ℝ} (hN : 1 < N) (hQ : 0 < Q)
    (F : ℕ) (c : ℝ) :
    N ^ (Real.logb N (Q ^ F) * c) = Q ^ ((F : ℝ) * c) := by
  rw [Real.rpow_mul (by linarith : 0 ≤ N),
    Real.rpow_logb (by linarith) (ne_of_gt hN) (pow_pos hQ F),
    ← Real.rpow_natCast Q F, ← Real.rpow_mul hQ.le]

/-- Paper: b:sp-inherit. The paper's stronger logarithmic tests imply the exact radix tests used by
all upper-leaf Fourier sums. -/
theorem inherited_radix_nonresonance {N Q beta : ℝ} (hN : 1 < N) (hQ : 1 ≤ Q)
    (F : ℕ)
    (hparent : ParentNonresonance N (Real.logb N (Q ^ (2 * F))) (fun _ : Fin 1 => beta)) :
    ∀ k : ℤ, 1 ≤ |(k : ℝ)| → |(k : ℝ)| ≤ Q ^ ((F : ℝ) / 10) →
      Q ^ (-(F : ℝ)) ≤ circleNorm ((k : ℝ) * beta) := by
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hfreq : N ^ (Real.logb N (Q ^ (2 * F)) / 10) = Q ^ ((F : ℝ) / 5) := by
    rw [div_eq_mul_inv, rpow_logarithmic_power hN hQpos]
    congr 1
    push_cast
    ring
  have hgap : N ^ (-Real.logb N (Q ^ (2 * F)) / 2) = Q ^ (-(F : ℝ)) := by
    rw [show -Real.logb N (Q ^ (2 * F)) / 2 = Real.logb N (Q ^ (2 * F)) * (-(1 / 2)) by ring,
      rpow_logarithmic_power hN hQpos]
    congr 1
    push_cast
    ring
  intro k hk hkbound
  have hbound : |(k : ℝ)| ≤ N ^ (Real.logb N (Q ^ (2 * F)) / 10) := by
    rw [hfreq]
    exact hkbound.trans (Real.rpow_le_rpow_of_exponent_le hQ (by have := Nat.cast_nonneg (α := ℝ) F; linarith))
  simpa only [hgap] using hparent 0 k hk hbound

/-- Paper: b:window-tree. The exact floor-selected radix tends to infinity, uniformly before all
data and all prefixes. -/
theorem tendsto_localRadix {shape : LocalShape} (fixed : LocalFixed shape) :
    Tendsto (fun N : ℝ => localRadix fixed (localEpsilon fixed) N) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventual_local_radix_bounds fixed,
    eventually_constant_le_rpow (show 0 < localEpsilon fixed / 2 by have := localEpsilon_pos fixed; positivity) (b : ℝ)]
      with N hradix hb
  have hQ : N ^ (localEpsilon fixed / 2) ≤ (localRadix fixed (localEpsilon fixed) N : ℝ) :=
    (hradix.2 fixed.reference.2.1).1.trans (by exact_mod_cast localBaseRadix_le_selected fixed _ _ fixed.reference.2.1)
  exact_mod_cast hb.trans hQ

end GelfondSarnak.Drawing
