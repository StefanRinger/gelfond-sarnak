module

public import GelfondSarnak.Foundation.CharactersCore

@[expose] public section

/-!
# Reading a lower residue through a circle dilation

This exact identity converts the original arc marginal condition into
the residue marginal condition used by the carry estimate.
-/

set_option autoImplicit false

namespace GelfondSarnak

/-- Paper: b:lem-randomoffsets. A real window is the Euclidean residue of the scaled integer floor.
-/
theorem windowReadout_eq_floor_emod {Q : ℕ} (hQ : 0 < Q) (x : ℝ) :
    windowReadout Q x = (⌊(Q : ℝ) * x⌋ % (Q : ℤ)).toNat := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h := floor_mul_fract_div_natCast hQ ((Q : ℝ) * x)
  rw [mul_div_cancel_left₀ x hQr] at h
  exact congrArg Int.toNat h

/-- Paper: b:lem-randomoffsets. The lower residue is read exactly from the dilated circle offset. -/
theorem windowReadout_mod_dvd {Q Q₀ : ℕ} (hQ₀ : 0 < Q₀) (hdiv : Q₀ ∣ Q) (x : ℝ) :
    windowReadout Q x % Q₀ = windowReadout Q₀ (((Q / Q₀ : ℕ) : ℝ) * x) := by
  by_cases hQ : Q = 0
  · simp [hQ, windowReadout]
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ
  have hmul : Q₀ * (Q / Q₀) = Q := Nat.mul_div_cancel' hdiv
  have hmulR : (Q₀ : ℝ) * (Q / Q₀ : ℕ) = Q := by exact_mod_cast hmul
  rw [windowReadout_eq_floor_emod hQpos, windowReadout_eq_floor_emod hQ₀,
    ← mul_assoc, hmulR]
  have hmod := Int.toNat_emod (x := ⌊(Q : ℝ) * x⌋ % (Q : ℤ)) (y := (Q₀ : ℤ))
    (Int.emod_nonneg _ (by exact_mod_cast hQ)) (Int.natCast_nonneg Q₀)
  simp only [Int.toNat_natCast] at hmod
  rw [← hmod, Int.emod_emod_of_dvd _ (by exact_mod_cast hdiv)]

end GelfondSarnak
