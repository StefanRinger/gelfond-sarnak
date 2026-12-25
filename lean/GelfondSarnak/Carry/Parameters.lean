module

public import GelfondSarnak.Carry.Moments
public import GelfondSarnak.Carry.Scale
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# The explicit parameters of the random-offset bound

The two radix sizes are the least powers prescribed in the paper.
Their exponents, the contraction rate, and the final power-saving
exponent are definitions rather than existential choices.
-/

noncomputable section

namespace GelfondSarnak

/-- Paper: `b:lem-randomoffsets`, exponent of the least power above the lower clearance threshold.
-/
def carryLowerExponent (a s q : ℕ) : ℕ := Nat.clog q (32 * s * (a + 2) ^ 2)

/-- Paper: `b:lem-randomoffsets`, exponent of the least power above the upper clearance threshold.
-/
def carryUpperExponent (s q : ℕ) : ℕ := Nat.clog q (16 * s * q)

/-- Paper: `b:lem-randomoffsets`, the exponent denoted by `b` after `R = ZH = q^b`. -/
def carryRadixExponent (a s q : ℕ) : ℕ := carryLowerExponent a s q + carryUpperExponent s q

/-- Paper: `b:lem-randomoffsets`, the complete radix `R`. -/
def carryRadix (a s q : ℕ) : ℕ := q ^ carryRadixExponent a s q

/-- Paper: `randombound`, the exact one-good-block loss `g`. -/
def carryRate (a s q : ℕ) (w : ℕ → ℝ) : ℝ :=
  carryDefect q w / (((carryRadix a s q) ^ (a + 1) : ℕ) : ℝ)

/-- Paper: `randombound`, the explicit power-saving exponent. -/
def carrySavingExponent (a s q : ℕ) (w : ℕ → ℝ) : ℝ :=
  3 * carryRate a s q w / (8 * (carryRadixExponent a s q : ℝ) * Real.log q)

theorem carryLowerExponent_bound (a s : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    32 * s * (a + 2) ^ 2 ≤ q ^ carryLowerExponent a s q :=
  Nat.le_pow_clog (by omega) _

theorem carryUpperExponent_bound (s : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    16 * s * q ≤ q ^ carryUpperExponent s q := Nat.le_pow_clog (by omega) _

theorem carryLowerExponent_minimal (a s q b : ℕ) (h : 32 * s * (a + 2) ^ 2 ≤ q ^ b) :
    carryLowerExponent a s q ≤ b := Nat.clog_le_of_le_pow h

theorem carryUpperExponent_minimal (s q b : ℕ) (h : 16 * s * q ≤ q ^ b) :
    carryUpperExponent s q ≤ b := Nat.clog_le_of_le_pow h

theorem carryRadix_eq_mul (a s q : ℕ) :
    carryRadix a s q = q ^ carryLowerExponent a s q * q ^ carryUpperExponent s q := by
  simp only [carryRadix, carryRadixExponent, pow_add]

theorem carryRadix_pos (a s : ℕ) {q : ℕ} (hq : 2 ≤ q) : 0 < carryRadix a s q :=
  pow_pos (by omega) _

theorem carryRadixExponent_pos (a : ℕ) {s q : ℕ} (hs : 0 < s) (hq : 2 ≤ q) :
    0 < carryRadixExponent a s q := by
  have hu : 0 < carryUpperExponent s q := Nat.clog_pos (by omega) (by nlinarith)
  unfold carryRadixExponent
  omega

theorem two_mul_count_le_carryRadix (a : ℕ) {s q : ℕ} (hs : 0 < s) (hq : 2 ≤ q) :
    2 * s ≤ carryRadix a s q := by
  have hH := carryUpperExponent_bound s hq
  have hqpos : 0 < q := by omega
  have hZpos : 0 < q ^ carryLowerExponent a s q := pow_pos hqpos _
  have hH₂ : 2 * s ≤ q ^ carryUpperExponent s q := by nlinarith
  rw [carryRadix_eq_mul]
  have hmul := Nat.mul_le_mul_right (q ^ carryUpperExponent s q) (Nat.succ_le_of_lt hZpos)
  have hmul' : q ^ carryUpperExponent s q ≤
      q ^ carryLowerExponent a s q * q ^ carryUpperExponent s q := by simpa using hmul
  exact hH₂.trans hmul'

theorem carryRate_nonneg (a s q : ℕ) (w : ℕ → ℝ) : 0 ≤ carryRate a s q w :=
  div_nonneg (carryDefect_nonneg q w) (Nat.cast_nonneg _)

/-- Paper: `b:lem-randomoffsets`, the chosen radices guarantee the small exponential-moment
parameter. -/
theorem count_mul_carryRate_le_one (a : ℕ) {s q : ℕ} (hs : 0 < s) (hq : 2 ≤ q)
    (w : ℕ → ℝ) : (s : ℝ) * carryRate a s q w ≤ 1 := by
  have hR : 0 < carryRadix a s q := carryRadix_pos a s hq
  have hN : 0 < ((carryRadix a s q ^ (a + 1) : ℕ) : ℝ) := by positivity
  have hlarge : (2 * s : ℕ) ≤ carryRadix a s q ^ (a + 1) :=
    (two_mul_count_le_carryRadix a hs hq).trans (Nat.le_pow (by omega))
  have hlargeR : 2 * (s : ℝ) ≤ ((carryRadix a s q ^ (a + 1) : ℕ) : ℝ) := by
    exact_mod_cast hlarge
  unfold carryRate
  rw [← mul_div_assoc]
  apply (div_le_one hN).2
  have hprod := mul_le_mul_of_nonneg_left (carryDefect_le_two q w) (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  nlinarith

theorem carryRate_pos {a s q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ)
    (hactive : 0 < carryDefect q w) : 0 < carryRate a s q w := by
  have hR := carryRadix_pos a s hq
  exact div_pos hactive (by positivity)

/-- Paper: `randombound`, activity makes the stated explicit exponent positive. -/
theorem carrySavingExponent_pos {a s q : ℕ} (hs : 0 < s) (hq : 2 ≤ q) (w : ℕ → ℝ)
    (hactive : 0 < carryDefect q w) : 0 < carrySavingExponent a s q w :=
  carry_power_exponent_pos hq (carryRadixExponent_pos a hs hq) (carryRate_pos hq w hactive)

end GelfondSarnak
