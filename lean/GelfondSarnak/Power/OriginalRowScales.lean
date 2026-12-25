import GelfondSarnak.Power.OriginalRowCombination

/-! # Exact original scale factors in the power Taylor rows

The normalized multipliers and the logarithmic scale ratio are inserted
into the genuine row coefficients. These identities precede all column
dominance or lower-amplitude estimates and retain the same common modulus.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-powerscales. The actual multiplier normalized by the
original dyadic scales. -/
def normalizedPowerMultiplier (X Y multiplier : ℝ) : ℝ := multiplier * Y / X

/-- Paper: b:sp-powerscales. A positive original multiplier remains
positive under its actual dyadic normalization. -/
theorem normalizedPowerMultiplier_pos {X Y multiplier : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hmultiplier : 0 < multiplier) :
    0 < normalizedPowerMultiplier X Y multiplier :=
  div_pos (mul_pos hmultiplier hY) hX

/-- Paper: b:sp-powerscales. The actual normalized multiplier
recovers exactly the original product multiplier*Y. -/
theorem normalizedPowerMultiplier_mul_scale {X Y multiplier : ℝ} (hX : X ≠ 0) :
    normalizedPowerMultiplier X Y multiplier * X = multiplier * Y := by
  unfold normalizedPowerMultiplier
  exact div_mul_cancel₀ _ hX

/-- Paper: b:sp-powerscales. The original real-power row factor is
exactly the normalized multiplier factor times its true scale exponent.
The relation X=Y^rho is used as an equality of the original scales. -/
theorem originalPowerRow_scale_identity {X Y multiplier rho : ℝ}
    (hY : 0 < Y) (hmultiplier : 0 < multiplier) (hscale : X = Y ^ rho)
    (exponent : ℝ) (j : ℕ) :
    multiplier ^ exponent * Y ^ (exponent - (j : ℝ)) =
      (normalizedPowerMultiplier X Y multiplier) ^ exponent *
        Y ^ (exponent * rho - (j : ℝ)) := by
  have hX : 0 < X := hscale.symm ▸ Real.rpow_pos_of_pos hY rho
  have hell := normalizedPowerMultiplier_pos hX hY hmultiplier
  have hproduct : (normalizedPowerMultiplier X Y multiplier) ^ exponent * X ^ exponent =
      multiplier ^ exponent * Y ^ exponent := by
    rw [← Real.mul_rpow hell.le hX.le, normalizedPowerMultiplier_mul_scale hX.ne']
    exact Real.mul_rpow hmultiplier.le hY.le
  have hXpower : X ^ exponent = Y ^ (exponent * rho) := by
    rw [hscale, ← Real.rpow_mul hY.le, mul_comm rho exponent]
  calc
    _ = (multiplier ^ exponent * Y ^ exponent) / Y ^ (j : ℝ) := by
      rw [Real.rpow_sub hY]
      ring
    _ = ((normalizedPowerMultiplier X Y multiplier) ^ exponent * X ^ exponent) /
        Y ^ (j : ℝ) := by rw [hproduct]
    _ = (normalizedPowerMultiplier X Y multiplier) ^ exponent *
        (Y ^ (exponent * rho) / Y ^ (j : ℝ)) := by rw [hXpower]; ring
    _ = _ := by rw [← Real.rpow_sub hY]

/-- Paper: b:sp-powerscales. The actual normalized row coefficient
has precisely the paper's ell^(c-h) and Y^((c-h)rho-j) factors. The
original frequency, binomial coefficients and common modulus are retained. -/
theorem originalPowerRowAmplitude_eq_scale_factors (c scale modulus : ℝ)
    (h j : ℕ) (frequency : ℤ) {X Y multiplier rho : ℝ}
    (hY : 0 < Y) (hmultiplier : 0 < multiplier) (hscale : X = Y ^ rho) :
    originalPowerRowAmplitude c scale modulus Y multiplier h j frequency =
      ((frequency : ℝ) * scale * powerBinomial c h * powerBinomial (c - (h : ℝ)) j) *
        (normalizedPowerMultiplier X Y multiplier) ^ (c - (h : ℝ)) *
          Y ^ ((c - (h : ℝ)) * rho - (j : ℝ)) / modulus := by
  have hexponent : c - ((h + j : ℕ) : ℝ) = (c - (h : ℝ)) - (j : ℝ) := by
    push_cast
    ring
  have hfactor := originalPowerRow_scale_identity hY hmultiplier hscale (c - (h : ℝ)) j
  unfold originalPowerRowAmplitude
  rw [hexponent]
  calc
    _ = ((frequency : ℝ) * scale * powerBinomial c h * powerBinomial (c - (h : ℝ)) j) *
        (multiplier ^ (c - (h : ℝ)) * Y ^ ((c - (h : ℝ)) - (j : ℝ))) / modulus := by ring
    _ = _ := by rw [hfactor]; ring

/-- Paper: b:sp-powerscales. Every actual column inherits the exact
original scale factors before any dominant h or separation test is chosen. -/
theorem originalPowerColumnAmplitude_eq_scale_factors {κ : Type*} [Fintype κ]
    (r : ℕ) (c scale modulus : ℝ) (multiplier : κ → ℝ) (h j : κ → ℕ)
    (frequency : κ → ℤ) {X Y rho : ℝ} (hY : 0 < Y)
    (hmultiplier : ∀ row, 0 < multiplier row) (hscale : X = Y ^ rho)
    (column : Fin r) :
    originalPowerColumnAmplitude r c scale modulus Y multiplier h j frequency column =
      ∑ row : κ, if h row + j row = column.val + 1 then
        ((frequency row : ℝ) * scale * powerBinomial c (h row) *
          powerBinomial (c - (h row : ℝ)) (j row)) *
            (normalizedPowerMultiplier X Y (multiplier row)) ^ (c - (h row : ℝ)) *
              Y ^ ((c - (h row : ℝ)) * rho - (j row : ℝ)) / modulus else 0 := by
  unfold originalPowerColumnAmplitude
  apply Finset.sum_congr rfl
  intro row _
  split_ifs with hcolumn
  · exact originalPowerRowAmplitude_eq_scale_factors c scale modulus (h row) (j row)
      (frequency row) hY (hmultiplier row) hscale
  · rfl

end GelfondSarnak.PowerTransfer
