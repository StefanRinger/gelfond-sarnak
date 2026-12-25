module

public import GelfondSarnak.Transfer.RowBudget
public import GelfondSarnak.Parameters.PowerBudgets

@[expose] public section

/-! Floor losses and the original long interval in the common weight calculation. -/
set_option autoImplicit false
namespace GelfondSarnak.Transfer
noncomputable section
open Filter Parameters

/-- A square-length interval controls every positive reciprocal-power linear
separation with its exact remaining exponent. -/
theorem linear_error_of_square_length {R : ℝ} (hR : 0 < R) {L : ℕ}
    (hL : R ^ 2 / 2 ≤ (L : ℝ)) (a : ℝ) :
    1 / (2 * L * R ^ (-a)) ≤ R ^ (a - 2) := by
  have hgap := Real.rpow_pos_of_pos hR (-a)
  calc
    _ ≤ 1 / (R ^ 2 * R ^ (-a)) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith : R ^ 2 ≤ 2 * L) hgap.le)
    _ = R ^ (a - 2) := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]
      norm_num only [Nat.cast_ofNat]
      rw [show (2 : ℝ) + -a = -(a - 2) by ring, Real.rpow_neg hR.le]
      simp

/-- The higher-degree endpoint term is controlled before any limit or
polynomial sample is selected. -/
theorem endpoint_error_of_square_length {N R : ℝ} (hN : 0 < N) (hR : 0 < R)
    {L : ℕ} (hL : R ^ 2 / 2 ≤ (L : ℝ)) {J K : ℝ}
    (hscale : N ^ K ≤ R) {B : ℕ} (hB : (B : ℝ) ≤ N ^ J) (r : ℕ) :
    6 * (2 : ℝ) ^ r * B / L ≤ 12 * (2 : ℝ) ^ r * N ^ (J - 2 * K) := by
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  calc
    _ ≤ 6 * (2 : ℝ) ^ r * N ^ J / L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) hLpos.le
    _ ≤ 6 * (2 : ℝ) ^ r * N ^ J / (R ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hL
    _ ≤ 6 * (2 : ℝ) ^ r * N ^ J / ((N ^ K) ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hscale 2) (by norm_num))
    _ = _ := by
      rw [rpow_nat_power hN.le, Real.rpow_sub hN]
      norm_num only [Nat.cast_ofNat]
      rw [show K * 2 = 2 * K by ring]
      ring

/-- The zero-difference contribution loses only a factor two from the exact floor. -/
theorem zero_error_of_floor {N J : ℝ} (hN : 0 < N) (hscale : 2 ≤ N ^ J) (r : ℕ) :
    (r : ℝ) / (⌊N ^ J⌋₊ : ℝ) ≤ (2 * r) * N ^ (-J) := by
  have hfloor := half_le_floor hscale
  calc
    _ ≤ (r : ℝ) / (N ^ J / 2) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hfloor
    _ = _ := by rw [Real.rpow_neg hN.le]; ring

/-- The full integer frequency multiplier has its exact exponent before
absorbing the fixed factorial. -/
theorem row_frequency_floor_bound {N : ℝ} (hN : 0 < N) (r : ℕ) (J H C : ℝ) :
    (r.factorial : ℝ) * (⌊N ^ J⌋₊ : ℝ) ^ r * ((⌊N ^ H⌋₊ : ℝ) * N ^ C) ≤
      (r.factorial : ℝ) * N ^ ((r : ℝ) * J + H + C) := by
  calc
    _ ≤ (r.factorial : ℝ) * (N ^ J) ^ r * (N ^ H * N ^ C) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hN.le _)) r)
          (Nat.cast_nonneg _)
      · exact mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hN.le _))
          (Real.rpow_nonneg hN.le _)
      · positivity
      · positivity
    _ = _ := by
      rw [rpow_nat_power hN.le]
      calc
        _ = (r.factorial : ℝ) * (N ^ (J * r) * (N ^ H * N ^ C)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hN, ← Real.rpow_add hN]
          congr 2
          ring

/-- The chosen mode error has exactly the common power denominator. -/
theorem weight_mode_error_power {N : ℝ} (hN : 0 ≤ N) (r B : ℕ) :
    (N ^ (-(12 * weightG r B : ℕ) : ℝ)) ^ (2 ^ r) =
      N ^ (-(weightModePower r B : ℕ) : ℝ) := by
  rw [rpow_nat_power hN]
  congr 1
  simp only [weightModePower, Nat.cast_mul, Nat.cast_ofNat]
  ring

end
end GelfondSarnak.Transfer
