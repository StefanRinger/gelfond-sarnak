module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semifield
public import GelfondSarnak.Foundation.Tactics

@[expose] public section

/-! # Converting block contraction to a power of the observation scale -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

/-- The number of complete radix blocks below a real observation scale. -/
def radixBlockCount (R Q : ℝ) : ℕ := ⌊Real.log Q / Real.log R⌋₊

/-- Paper: b:lem-randomoffsets. The block count loses less than one block. -/
theorem log_ratio_sub_one_lt_radixBlockCount (R Q : ℝ) :
    Real.log Q / Real.log R - 1 < (radixBlockCount R Q : ℝ) :=
  Nat.sub_one_lt_floor _

/-- Paper: b:lem-randomoffsets. Exponential contraction in complete blocks
is a power saving in the original scale, with the exact lost-block prefactor. -/
theorem exp_radixBlockCount_le_rpow {R Q g : ℝ}
    (hQ : 0 < Q) (hg : 0 ≤ g) :
    Real.exp (-3 * g * (radixBlockCount R Q : ℝ) / 8) ≤
      Real.exp (3 * g / 8) * Real.rpow Q (-3 * g / (8 * Real.log R)) := by
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hQ, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hfloor := (log_ratio_sub_one_lt_radixBlockCount R Q).le
  have hmul := mul_le_mul_of_nonneg_left hfloor hg
  have hid : Real.log Q * (-3 * g / (8 * Real.log R)) =
      -3 * g * (Real.log Q / Real.log R) / 8 := by ring
  rw [hid]
  nlinarith

/-- Paper: b:lem-randomoffsets. The exponent for a radix `q^B`. -/
theorem exp_powerRadixBlockCount_le_rpow {q B : ℕ} {Q g : ℝ}
    (hQ : 0 < Q) (hg : 0 ≤ g) :
    Real.exp (-3 * g * (radixBlockCount ((q : ℝ) ^ B) Q : ℝ) / 8) ≤
      Real.exp (3 * g / 8) * Real.rpow Q (-3 * g / (8 * (B : ℝ) * Real.log q)) := by
  have h := exp_radixBlockCount_le_rpow (R := (q : ℝ) ^ B) hQ hg
  simpa only [Real.log_pow, mul_assoc] using h

/-- Paper: b:lem-randomoffsets. A positive defect gives a positive exponent. -/
theorem carry_power_exponent_pos {q B : ℕ} {g : ℝ}
    (hq : 2 ≤ q) (hB : 0 < B) (hg : 0 < g) :
    0 < 3 * g / (8 * (B : ℝ) * Real.log q) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hlog := Real.log_pos hqR
  positivity

/-- Paper: b:lem-randomoffsets. Complete `q^B` blocks in `q^k` are
exactly counted by the Euclidean quotient `k / B`. -/
theorem radixBlockCount_powers {q B : ℕ} (hq : 2 ≤ q) (hB : 0 < B) (k : ℕ) :
    radixBlockCount ((q : ℝ) ^ B) ((q : ℝ) ^ k) = k / B := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlog : Real.log q ≠ 0 := (Real.log_pos hqR).ne'
  unfold radixBlockCount
  rw [Real.log_pow, Real.log_pow]
  have hratio : (k : ℝ) * Real.log q / ((B : ℝ) * Real.log q) = (k : ℝ) / B := by
    field_simp
  rw [hratio]
  exact Nat.floor_div_eq_div k B

/-- Paper: b:lem-randomoffsets. The complete-block modulus divides
the original observation modulus, leaving an actual integral upper block. -/
theorem power_radixBlockCount_dvd {q B : ℕ} (hq : 2 ≤ q) (hB : 0 < B) (k : ℕ) :
    (q ^ B) ^ radixBlockCount ((q : ℝ) ^ B) ((q : ℝ) ^ k) ∣ q ^ k := by
  rw [radixBlockCount_powers hq hB k, ← pow_mul]
  apply pow_dvd_pow q
  simpa only [Nat.mul_comm] using Nat.div_mul_le_self k B

end GelfondSarnak
