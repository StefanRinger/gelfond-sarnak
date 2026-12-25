import GelfondSarnak.Automata.ResetWords
import Mathlib.Tactic.FieldSimp

/-! # Exact reset probabilities for uniformly distributed digit words -/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped Classical Topology
open Filter

/-- Paper: thm:automatic-prime. After division by the total number
of words, the disjoint-trial count is exactly the geometric failure rate. -/
theorem reset_count_ratio {q r : ℕ} (hq : 1 ≤ q) (m t : ℕ) :
    (((q ^ r - 1) ^ m * q ^ t : ℕ) : ℝ) / (q : ℝ) ^ (m * r + t) =
      (1 - ((q : ℝ) ^ r)⁻¹) ^ m := by
  have hqr : (1 : ℕ) ≤ q ^ r := one_le_pow₀ hq
  have hqr0 : (q : ℝ) ^ r ≠ 0 := ne_of_gt (block_card_pos hq r)
  have hqt0 : (q : ℝ) ^ t ≠ 0 := ne_of_gt (block_card_pos hq t)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hqr, Nat.cast_pow,
    Nat.cast_one, Nat.cast_pow, pow_add, Nat.mul_comm m r, pow_mul,
    mul_div_mul_right _ _ hqt0, ← div_pow]
  congr 1
  field_simp

/-- Paper: thm:automatic-prime, b:finite-window. The fraction of
length-`L` words avoiding the reset is bounded by the stated error term. -/
theorem avoidsReset_fraction_le {q r : ℕ} (hq : 1 ≤ q)
    (z : DigitBlock q r) (L : ℕ) :
    (Fintype.card {w : DigitBlock q L // AvoidsReset z w} : ℝ) / (q : ℝ) ^ L ≤
      resetProbability q r L := by
  have hsplit : L / r * r + L % r = L := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod L r
  have hcount : Fintype.card {w : DigitBlock q L // AvoidsReset z w} ≤
      (q ^ r - 1) ^ (L / r) * q ^ (L % r) := by
    calc
      _ = Fintype.card
          {w : DigitBlock q (L / r * r + L % r) // AvoidsReset z w} :=
        (congrArg (fun K : ℕ => Fintype.card
          {w : DigitBlock q K // AvoidsReset z w}) hsplit).symm
      _ ≤ _ := card_avoidsReset_le z (L / r) (L % r)
  have hcountR : (Fintype.card {w : DigitBlock q L // AvoidsReset z w} : ℝ) ≤
      (((q ^ r - 1) ^ (L / r) * q ^ (L % r) : ℕ) : ℝ) := by
    exact_mod_cast hcount
  calc
    _ ≤ (((q ^ r - 1) ^ (L / r) * q ^ (L % r) : ℕ) : ℝ) / (q : ℝ) ^ L :=
      div_le_div_of_nonneg_right hcountR (block_card_pos hq L).le
    _ = resetProbability q r L := by
      simpa only [hsplit, resetProbability] using
        reset_count_ratio (r := r) hq (L / r) (L % r)

/-- Paper: thm:automatic-prime. Uniform digit words contain every
fixed nonempty reset with probability tending to one. -/
theorem avoidsReset_fraction_tendsto_zero {q r : ℕ} (hq : 1 ≤ q) (hr : 0 < r)
    (z : DigitBlock q r) :
    Tendsto (fun L : ℕ =>
      (Fintype.card {w : DigitBlock q L // AvoidsReset z w} : ℝ) / (q : ℝ) ^ L)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun L => div_nonneg (Nat.cast_nonneg _) (block_card_pos hq L).le)
    (fun L => avoidsReset_fraction_le hq z L)
  exact resetProbability_tendsto_zero hq hr

end GelfondSarnak.Automata
