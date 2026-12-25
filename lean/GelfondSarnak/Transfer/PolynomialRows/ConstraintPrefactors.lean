module

public import GelfondSarnak.Transfer.PolynomialRows.SignedCircleBounds

@[expose] public section

/-! Every actual constraint has an integer prefactor divisible by the single enlarged denominator.
-/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial

/-- The first coordinate uses its linear prefactor; higher coordinates use `d^k/M_b`. -/
def constraintPrefactor (linear d M k : ℕ) : ℕ := if k = 1 then linear else d ^ k / M

/-- The actual shift clears the common denominator even after dividing by the bottom modulus. -/
theorem constraint_shift_square_dvd (b D M u : ℕ) (hMD : M ∣ D ^ 2) :
    M * b ∣ (b * D * u) ^ 2 := by
  have hb : b ∣ b ^ 2 := by simpa only [pow_one] using pow_dvd_pow b (show 1 ≤ 2 by omega)
  have hh := dvd_mul_of_dvd_left (mul_dvd_mul hMD hb) (u ^ 2)
  simpa only [mul_pow, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh

/-- Divisibility at order two persists at every required higher order. -/
theorem constraintPrefactor_dvd {b linear d M k : ℕ}
    (hlinear : b ∣ linear) (hsquare : M * b ∣ d ^ 2) (hk : 1 ≤ k) :
    b ∣ constraintPrefactor linear d M k := by
  unfold constraintPrefactor
  split_ifs with hk1
  · exact hlinear
  · exact Nat.dvd_div_of_mul_dvd (hsquare.trans (pow_dvd_pow d (by omega)))

/-- The actual higher natural prefactor is exactly the real quotient. -/
theorem constraintPrefactor_cast {linear d M k : ℕ} (hM : 1 ≤ M) (hMD : M ∣ d ^ 2)
    (hk : 1 ≤ k) :
    (constraintPrefactor linear d M k : ℝ) = if k = 1 then (linear : ℝ) else (d : ℝ) ^ k / M := by
  unfold constraintPrefactor
  split_ifs with hk1
  · rfl
  · rw [Nat.cast_div (hMD.trans (pow_dvd_pow d (by omega))) (by
      exact_mod_cast (show M ≠ 0 by omega)), Nat.cast_pow]

/-- Paper: b:sp-avoid.
Each actual polynomial circle coordinate is its normalized original row
multiplied by the cleared positive-order integer prefactor. -/
theorem constraint_coordinate_prefactor {κ : Type*} (order : κ → ℕ)
    (degree denominator D M : ℕ) (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horder : ∀ a, order a ≤ degree) (hMD : M ∣ D ^ 2)
    (value : κ → ℝ) (u : ℕ) (a : ConstraintLabel order) :
    (constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD).coordinate value (fun _ => 0) u a =
      (((constraintPrefactor (constraintDenominator degree denominator * u)
        (constraintDenominator degree denominator * D * u) M (a.2.val + 1) : ℝ) *
          (value a.1 / (denominator : ℝ) ^ order a.1) : ℝ) : UnitAddCircle) := by
  have hsquare := constraint_shift_square_dvd (constraintDenominator degree denominator) D M u hMD
  have hMdiv : M ∣ (constraintDenominator degree denominator * D * u) ^ 2 :=
    (dvd_mul_right M _).trans hsquare
  rw [constraintCoordinates_coordinate, constraintPrefactor_cast hM hMdiv (by omega)]
  have he : a.2.val + 1 = 1 ↔ a.2.val = 0 := by omega
  simp only [he, Nat.cast_mul, Int.cast_natCast]
  split_ifs <;> congr 1 <;> ring

/-- The first and higher shift prefactors obey exactly the paper's `R₀` identity. -/
theorem constraint_linear_shift_relation (b D R₀ u : ℕ) :
    (b * u) * (D * R₀) = R₀ * (b * D * u) := by ring

/-- If the shift and the original linear prefactor fit a common scale,
every required coordinate prefactor fits its degree power. -/
theorem constraintPrefactor_le_power {linear d M k degree : ℕ}
    (hlinear : linear ≤ d) (hd : 1 ≤ d) (hdegree : 1 ≤ degree) (hk : k ≤ degree) :
    constraintPrefactor linear d M k ≤ d ^ degree := by
  unfold constraintPrefactor
  split_ifs
  · exact hlinear.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hd hdegree)
  · exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right hd hk)

end
end GelfondSarnak.Transfer.PolynomialRows
