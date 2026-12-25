import GelfondSarnak.Automata.ResetProbability
import GelfondSarnak.Carry.Iteration
import GelfondSarnak.Carry.Scale

/-!
# Explicit power saving for actual reset failures

The disjoint reset trials are converted to a power of the original
base scale, retaining the exact one-block prefactor.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

open scoped Classical

/-- The explicit positive saving furnished by one nonempty reset word. -/
def resetSavingExponent (q r : ℕ) : ℝ :=
  ((q : ℝ) ^ r)⁻¹ / ((r : ℝ) * Real.log q)

/-- Paper: b:finite-window. Every nonempty reset word gives a
strictly positive exponent at the original base scale. -/
theorem resetSavingExponent_pos {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r) :
    0 < resetSavingExponent q r := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hlog := Real.log_pos hqR
  unfold resetSavingExponent
  positivity

/-- Paper: b:finite-window. The actual geometric reset bound
is an explicit power saving, including the incomplete final trial. -/
theorem resetProbability_power_bound {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r) (L : ℕ) :
    resetProbability q r L ≤ Real.exp (((q : ℝ) ^ r)⁻¹) *
      ((q : ℝ) ^ L) ^ (-resetSavingExponent q r) := by
  let ρ : ℝ := ((q : ℝ) ^ r)⁻¹
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hqR)
  have hgeom : resetProbability q r L ≤ Real.exp (-ρ * (L / r : ℕ)) :=
    one_sub_pow_le_exp_neg_mul ρ hρ1 (L / r)
  have hscale := exp_powerRadixBlockCount_le_rpow (q := q) (B := r)
    (Q := (q : ℝ) ^ L) (g := 8 * ρ / 3) (by positivity) (by positivity)
  rw [radixBlockCount_powers hq hr L] at hscale
  have hleft : -3 * (8 * ρ / 3) * (L / r : ℕ) / 8 = -ρ * (L / r : ℕ) := by ring
  have hconstant : 3 * (8 * ρ / 3) / 8 = ρ := by ring
  have hexponent : -3 * (8 * ρ / 3) / (8 * (r : ℝ) * Real.log q) =
      -resetSavingExponent q r := by
    unfold resetSavingExponent
    dsimp [ρ]
    ring
  rw [hleft, hconstant, hexponent] at hscale
  exact hgeom.trans hscale

/-- Paper: b:finite-window. The fraction of actual words
missing a fixed reset satisfies the explicit power bound. -/
theorem avoidsReset_fraction_power_bound {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r)
    (z : DigitBlock q r) (L : ℕ) :
    (Fintype.card {w : DigitBlock q L // AvoidsReset z w} : ℝ) / (q : ℝ) ^ L ≤
      Real.exp (((q : ℝ) ^ r)⁻¹) * ((q : ℝ) ^ L) ^ (-resetSavingExponent q r) :=
  (avoidsReset_fraction_le (by omega) z L).trans (resetProbability_power_bound hq hr L)

end
end GelfondSarnak.Automata
