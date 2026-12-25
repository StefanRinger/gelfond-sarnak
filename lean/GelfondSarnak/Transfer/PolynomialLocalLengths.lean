module

public import GelfondSarnak.Transfer.PolynomialRows.LocalEpsilonControl
public import GelfondSarnak.Parameters.ActualGridBands

@[expose] public section

/-! # The original local intervals fit the true polynomial-transfer box -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Transfer
open Parameters Targets PolynomialRows Filter

/-- Paper: b:sp-iteration, b:sp-lowform. The original prescribed
epsilon leaves the full inner interval Q^300 inside the original local
scale, without shortening the interval in the local window theorem. -/
theorem eventually_polynomial_local_lengths {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ)) :
    ∀ᶠ N : ℝ in atTop,
      (localRadix fixed (localEpsilon fixed) N : ℝ) ≤ N ∧
      (localInnerLength fixed (localEpsilon fixed) N : ℝ) ≤ N := by
  have heps : localEpsilon fixed ≤ (1 / 1000 : ℝ) :=
    (localEpsilon_le_testPower fixed hs).trans hcap
  filter_upwards [eventual_local_radix_bounds fixed, eventually_ge_atTop (1 : ℝ)] with N hradix hN
  constructor
  · exact hradix.1.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN (by linarith : localEpsilon fixed ≤ 1))
  · change ((localRadix fixed (localEpsilon fixed) N ^ 300 : ℕ) : ℝ) ≤ N
    rw [Nat.cast_pow]
    calc
      _ ≤ (N ^ localEpsilon fixed) ^ (300 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hradix.1 300
      _ = N ^ (localEpsilon fixed * (300 : ℝ)) := rpow_nat_power (zero_le_one.trans hN) _ _
      _ ≤ N := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN
          (by linarith : localEpsilon fixed * (300 : ℝ) ≤ 1)

/-- Paper: b:sp-iteration, b:sp-lowform. At the actual local
scale Y^zeta, the full original inner interval remains inside the real
remainder interval supplied by the polynomial weight construction. -/
theorem eventually_polynomial_transfer_lengths {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (hcap : fixed.testPower ≤ (1 / 1000 : ℝ))
    {zeta : ℝ} (hzeta : 0 < zeta) :
    ∀ᶠ Y : ℝ in atTop,
      (localRadix fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) ≤ Y ^ zeta ∧
      (localInnerLength fixed (localEpsilon fixed) (Y ^ zeta) : ℝ) ≤ Y ^ zeta :=
  (tendsto_rpow_atTop hzeta).eventually (eventually_polynomial_local_lengths fixed hs hcap)

end GelfondSarnak.Transfer
