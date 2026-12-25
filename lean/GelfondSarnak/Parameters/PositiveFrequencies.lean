module

public import GelfondSarnak.Parameters.FrequencyBounds

@[expose] public section

/-! # Positive integer indices represent every signed inherited frequency -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical

/-- Paper: `b:sp-inherit`, the sign of a Fourier index does not change circle distance. -/
theorem circleNorm_int_mul_natAbs (h : ℤ) (x : ℝ) :
    circleNorm ((h : ℝ) * x) = circleNorm ((h.natAbs : ℝ) * x) := by
  apply circleNorm_eq_of_abs_eq
  simp only [abs_mul, Nat.cast_natAbs, Int.cast_abs, abs_abs]

/-- Paper: `b:sp-inherit`, all signed frequencies in a real cutoff are represented by the finite
positive index set. -/
theorem exists_positive_frequency_index {cutoff : ℝ} (h : ℤ)
    (hpos : 1 ≤ |(h : ℝ)|) (hcutoff : |(h : ℝ)| ≤ cutoff) :
    ∃ j : Fin ⌊cutoff⌋₊, j.val + 1 = h.natAbs := by
  have hcast : (h.natAbs : ℝ) = |(h : ℝ)| := by simp only [Nat.cast_natAbs, Int.cast_abs]
  have hp : 1 ≤ h.natAbs := by exact_mod_cast (show (1 : ℝ) ≤ h.natAbs by rw [hcast]; exact hpos)
  have hc : h.natAbs ≤ ⌊cutoff⌋₊ := by
    apply (Nat.le_floor_iff (by linarith : 0 ≤ cutoff)).2
    rw [hcast]
    exact hcutoff
  exact ⟨⟨h.natAbs - 1, by omega⟩, by simp only; omega⟩

/-- Paper: `b:sp-step`, every finite positive sample lies in the prescribed multiplier interval. -/
theorem positiveSample_bounds {L : ℕ} (p : Fin L) :
    1 ≤ p.val + 1 ∧ p.val + 1 ≤ L := ⟨by omega, by omega⟩

/-- Paper: `b:sp-step`, the positive sample reader is the real cast of the chosen integer. -/
theorem positiveSample_eq_natCast {L : ℕ} (p : Fin L) :
    positiveSample p = ((p.val + 1 : ℕ) : ℝ) := by simp only [positiveSample, Nat.cast_add, Nat.cast_one]

end GelfondSarnak.Parameters
