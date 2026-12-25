import GelfondSarnak.Transfer.PolynomialRows.Multibase.HeightCancellation

/-! # Exact original same-base slope noncancellation

The crossed-product argument proves the height bound with exponent eight. This file keeps
the real original frequency caps and the original real powers in the two denominators.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:mb-powerseparation, b:sp-mix.
Two actual same-base rational slope contributions cannot cancel outside
the original eight-height neighborhood in the full eighth-power signed
frequency range. The crossed-product height theorem also covers height
zero and derives the first frequency's nonvanishing from any putative
cancellation, so no extra hypotheses on these data are needed. -/
theorem same_base_power_mixed_nonzero {Q : ℕ} (hQ : 2 ≤ Q)
    (height targetHeight : ℕ)
    (hfar : 8 < |(height : ℤ) - (targetHeight : ℤ)|)
    {k l : ℤ} (hl : l ≠ 0)
    (hkBound : |(k : ℝ)| ≤ (Q : ℝ) ^ (8 : ℕ))
    (hlBound : |(l : ℝ)| ≤ (Q : ℝ) ^ (8 : ℕ)) :
    (k : ℝ) / (Q : ℝ) ^ height + (l : ℝ) / (Q : ℝ) ^ targetHeight ≠ 0 := by
  have hkInteger : |k| ≤ (Q ^ 8 : ℕ) := by exact_mod_cast hkBound
  have hlInteger : |l| ≤ (Q ^ 8 : ℕ) := by exact_mod_cast hlBound
  intro hzero
  have hrelation : (k : ℝ) / ((Q ^ height : ℕ) : ℝ) +
      (l : ℝ) / ((Q ^ targetHeight : ℕ) : ℝ) = 0 := by
    simpa only [Nat.cast_pow] using hzero
  exact (not_le_of_gt hfar)
    (Transfer.PolynomialRows.same_base_cancellation_height_bound hQ height targetHeight
      hl hkInteger hlInteger hrelation)

end GelfondSarnak.PowerTransfer
