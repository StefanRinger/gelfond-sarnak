import GelfondSarnak.Power.PowerJet

/-! # The finite exponential estimate for the original shifted power phase -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open Set

/-- Paper: b:power-phase-single. The complete finite higher derivative estimate applies to the
actual shifted power, with its amplitude and both interval endpoints unchanged. -/
theorem interval_power_higher_derivative {c X amplitude shift : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (hX : 0 < X) (hamplitude : 0 < |amplitude|)
    {B n L : ℕ} (hn : 1 ≤ n) (hB : 0 < B) (hL : 0 < L) (A : ℤ) {K : ℝ} (hK : 0 < K)
    (hleft : X / 2 ≤ (A : ℝ) - n * B + shift)
    (hright : (A : ℝ) + L + n * B + shift ≤ 4 * X)
    (hbudget : (B : ℝ) ^ n * (|amplitude| * powerDerivativeUpper c (n + 1) * X ^ (c - (n + 1 : ℕ))) ≤ 1 / 2) :
    ‖intervalMean A L (fun y => e (amplitude * ((y : ℝ) + shift) ^ c))‖ ^ (2 ^ n) ≤
      n * ((2 * K + 1) / B) + vdError n B L +
        1 / ((L : ℝ) * (K ^ n * (|amplitude| * powerDerivativeLower c (n + 1) * X ^ (c - (n + 1 : ℕ))))) := by
  have hpos : 0 < (A : ℝ) - n * B + shift := (by positivity : 0 < X / 2).trans_le hleft
  have hbox : ∀ x ∈ Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B),
      X / 2 ≤ x + shift ∧ x + shift ≤ 4 * X := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbound := interval_higher_derivative hn hB hL (powerJet c amplitude shift) A hK
    (mul_pos (mul_pos hamplitude (powerDerivativeLower_pos hc _)) (Real.rpow_pos_of_pos hX _))
    (mul_nonneg (mul_nonneg (abs_nonneg _) (powerDerivativeUpper_nonneg _ _)) (Real.rpow_nonneg hX.le _))
    hbudget (powerJet_chain c amplitude shift (n + 1) hpos)
    (powerJet_signedBounds (n + 1) hX _ hbox)
    (powerJet_monotone_or_antitone c amplitude shift (n + 1) _
      (fun x hx => (by positivity : 0 < X / 2).trans_le (hbox x hx).1))
  simpa only [powerJet_zero] using hbound

end GelfondSarnak.PowerTransfer
