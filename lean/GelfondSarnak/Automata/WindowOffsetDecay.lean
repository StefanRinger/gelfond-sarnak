import GelfondSarnak.Automata.OffsetPointwise
import GelfondSarnak.Automata.BackwardIteration
import GelfondSarnak.Automata.ResetPowerSaving

/-!
# Original offset moments and the actual half-window scale

Failed common blocks are charged to the original foreign-offset bad sets.
The arithmetic-geometric mean step therefore uses precisely the original
one-offset moment majorant. Complete blocks start above the low half of
the digit window. Both their contraction and the actual low-reset error
are converted to powers of the original observation scale.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

/-- The actual simultaneous good condition for heterogeneous original
bad sets. The distinguished zero offset is omitted. -/
def automataGoodBlock {s R : ℕ} (j₀ : Fin s)
    (bad : Fin s → Finset (Fin R)) (d : Fin s → Fin R) : Prop :=
  ∀ j, j ≠ j₀ → d j ∉ bad j

/-- Paper: b:finite-window. The original failure count is the sum
of its literal block indicators, with zero distinguished failures. -/
theorem automataForeignFailureCount_eq_sum {s R m : ℕ} (j₀ : Fin s)
    (bad : Fin s → Finset (Fin R)) (d : Fin m → Fin s → Fin R) (j : Fin s) :
    automataForeignFailureCount j₀ bad d j =
      ∑ h : Fin m, if j = j₀ then 0 else if d h j ∈ bad j then 1 else 0 := by
  by_cases hj : j = j₀ <;> simp [automataForeignFailureCount, hj, blockFailureCount]

/-- Paper: b:finite-window. Every unsuccessful common block is
charged to at least one original foreign-offset failure. This is a
pointwise union bound, independent of the joint offset distribution. -/
theorem length_le_automataGoodBlockCount_add_failures {s R m : ℕ}
    (j₀ : Fin s) (bad : Fin s → Finset (Fin R)) (d : Fin m → Fin s → Fin R) :
    m ≤ backwardGoodBlockCount (automataGoodBlock j₀ bad) (List.ofFn d) +
      ∑ j : Fin s, automataForeignFailureCount j₀ bad d j := by
  have hpoint (h : Fin m) :
      1 ≤ (if automataGoodBlock j₀ bad (d h) then 1 else 0) +
        ∑ j : Fin s, if j = j₀ then 0 else if d h j ∈ bad j then 1 else 0 := by
    by_cases hg : automataGoodBlock j₀ bad (d h)
    · simp [hg]
    · obtain ⟨j, hj, hbad⟩ : ∃ j : Fin s, j ≠ j₀ ∧ d h j ∈ bad j := by
        by_contra hnone
        apply hg
        intro j hj hmem
        exact hnone ⟨j, hj, hmem⟩
      have hsum := Finset.single_le_sum (f := fun j : Fin s =>
        if j = j₀ then (0 : ℕ) else if d h j ∈ bad j then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa [hg, hj, hbad] using hsum
  calc
    m = ∑ _h : Fin m, (1 : ℕ) := by simp
    _ ≤ ∑ h : Fin m,
        ((if automataGoodBlock j₀ bad (d h) then 1 else 0) +
          ∑ j : Fin s, if j = j₀ then 0 else if d h j ∈ bad j then 1 else 0) :=
      Finset.sum_le_sum fun h _ => hpoint h
    _ = _ := by
      rw [Finset.sum_add_distrib, backwardGoodBlockCount,
        length_filter_ofFn_eq_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ =>
        (automataForeignFailureCount_eq_sum j₀ bad d j).symm

/-- Paper: b:finite-window. The square-root contraction obtained
from the true good-block count is bounded by the original one-offset
moment majorant. No joint independence or conditioned marginal appears. -/
theorem exp_automataGoodBlockCount_half_le_majorant {s R Q m : ℕ}
    (hR : 0 < R) (j₀ : Fin s) (bad : Fin s → Finset (Fin R))
    (D : Fin s → Fin Q) (g : ℝ) (hg : 0 ≤ g) :
    Real.exp (-g * (backwardGoodBlockCount (automataGoodBlock j₀ bad)
      (List.ofFn (fun h j => radixPrefix hR m (D j) h)) : ℝ) / 2) ≤
      automataOffsetMomentMajorant (m := m) hR j₀ bad D g := by
  let d : Fin m → Fin s → Fin R := fun h j => radixPrefix hR m (D j) h
  have hcount : (m : ℝ) ≤
      (backwardGoodBlockCount (automataGoodBlock j₀ bad) (List.ofFn d) : ℝ) +
      ∑ j : Fin s, (automataForeignFailureCount j₀ bad d j : ℝ) := by
    exact_mod_cast length_le_automataGoodBlockCount_add_failures j₀ bad d
  have hs : 0 < s := Nat.zero_lt_of_lt j₀.isLt
  have hexp := exp_sum_le_average_exp hs (g / 2)
    (fun j => (automataForeignFailureCount j₀ bad d j : ℝ))
  have hexponent :
      -g * (backwardGoodBlockCount (automataGoodBlock j₀ bad) (List.ofFn d) : ℝ) / 2 ≤
        -g * (m : ℝ) / 2 + g / 2 *
          ∑ j : Fin s, (automataForeignFailureCount j₀ bad d j : ℝ) := by
    nlinarith [mul_nonneg hg (sub_nonneg.mpr hcount)]
  calc
    _ ≤ Real.exp (-g * (m : ℝ) / 2 + g / 2 *
        ∑ j : Fin s, (automataForeignFailureCount j₀ bad d j : ℝ)) :=
      Real.exp_le_exp.mpr hexponent
    _ = Real.exp (-g * (m : ℝ) / 2) *
        Real.exp (g / 2 * ∑ j : Fin s, (automataForeignFailureCount j₀ bad d j : ℝ)) :=
      Real.exp_add _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [mul_div_assoc] using hexp

/-- The complete upper blocks after the literal low-half cut. -/
def halfWindowBlockCount (length blockLength : ℕ) : ℕ :=
  (length - length / 2) / blockLength

/-- Paper: b:finite-window. The actual complete-block modulus
divides the full upper digit modulus after the low-half cut. -/
theorem halfWindowBlockCount_dvd (q length blockLength : ℕ) :
    (q ^ blockLength) ^ halfWindowBlockCount length blockLength ∣
      q ^ (length - length / 2) := by
  rw [halfWindowBlockCount, ← pow_mul]
  apply pow_dvd_pow q
  simpa only [Nat.mul_comm] using Nat.div_mul_le_self (length - length / 2) blockLength

/-- Paper: b:finite-window. The upper half retains at least half
the original exponent, with no discarded-block correction. -/
theorem halfWindow_upper_rpow_le {q : ℕ} (hq : 2 ≤ q) (length : ℕ)
    (kappa : ℝ) (hkappa : 0 ≤ kappa) :
    ((q : ℝ) ^ (length - length / 2)) ^ (-kappa) ≤
      ((q : ℝ) ^ length) ^ (-kappa / 2) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqpos : (0 : ℝ) < q := by linarith
  have hlog : 0 ≤ Real.log q := (Real.log_pos hqR).le
  have hhalf : (length : ℝ) ≤ 2 * ((length - length / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show length ≤ 2 * (length - length / 2) by omega)
  rw [Real.rpow_def_of_pos (pow_pos hqpos _), Real.rpow_def_of_pos (pow_pos hqpos _),
    Real.log_pow, Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hhalf (mul_nonneg hlog hkappa)]

/-- Paper: b:finite-window. The original upper-block contraction
is a power of the original full observation scale. The only prefactor
is the exact loss of one incomplete upper block. -/
theorem exp_halfWindowBlockCount_le_rpow {q blockLength : ℕ}
    (hq : 2 ≤ q) (hblockLength : 0 < blockLength) (length : ℕ)
    (g : ℝ) (hg : 0 ≤ g) :
    Real.exp (-3 * g * (halfWindowBlockCount length blockLength : ℝ) / 8) ≤
      Real.exp (3 * g / 8) *
        ((q : ℝ) ^ length) ^ (-3 * g / (16 * (blockLength : ℝ) * Real.log q)) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqpos : (0 : ℝ) < q := by linarith
  have hbR : (0 : ℝ) < blockLength := by exact_mod_cast hblockLength
  have hlog := Real.log_pos hqR
  have hscale := exp_powerRadixBlockCount_le_rpow (q := q) (B := blockLength)
    (Q := (q : ℝ) ^ (length - length / 2)) (g := g) (by positivity) hg
  rw [radixBlockCount_powers hq hblockLength] at hscale
  have hpow := halfWindow_upper_rpow_le hq length
    (3 * g / (8 * (blockLength : ℝ) * Real.log q)) (by positivity)
  have hexponent : -(3 * g / (8 * (blockLength : ℝ) * Real.log q)) / 2 =
      -3 * g / (16 * (blockLength : ℝ) * Real.log q) := by ring
  rw [hexponent] at hpow
  exact hscale.trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.rpow_eq_pow, neg_div, neg_mul] using hpow)
    (Real.exp_pos _).le)

/-- Paper: b:finite-window. A positive uniform block loss produces
a strictly positive saving at the original full observation scale. -/
theorem halfWindow_saving_pos {q blockLength : ℕ} {g : ℝ}
    (hq : 2 ≤ q) (hblockLength : 0 < blockLength) (hg : 0 < g) :
    0 < 3 * g / (16 * (blockLength : ℝ) * Real.log q) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hbR : (0 : ℝ) < blockLength := by exact_mod_cast hblockLength
  have hlog := Real.log_pos hqR
  positivity

/-- Paper: b:finite-window. The literal low-half rounding
loses at most one base digit in a negative-power estimate. -/
theorem halfWindow_lower_rpow_le {q : ℕ} (hq : 2 ≤ q) (length : ℕ)
    (kappa : ℝ) (hkappa : 0 ≤ kappa) :
    ((q : ℝ) ^ (length / 2)) ^ (-kappa) ≤
      (q : ℝ) ^ kappa * ((q : ℝ) ^ length) ^ (-kappa / 2) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqpos : (0 : ℝ) < q := by linarith
  have hlog : 0 ≤ Real.log q := (Real.log_pos hqR).le
  have hhalf : (length : ℝ) ≤ 2 * ((length / 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show length ≤ 2 * (length / 2) + 2 by omega)
  rw [Real.rpow_def_of_pos (pow_pos hqpos _), Real.rpow_def_of_pos hqpos,
    Real.rpow_def_of_pos (pow_pos hqpos _), ← Real.exp_add, Real.log_pow, Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hhalf (mul_nonneg hlog hkappa)]

/-- Paper: b:finite-window. The actual reset probability at
the literal low-half length decays as a power of the full observation
scale, retaining the incomplete-trial and rounding constants. -/
theorem resetProbability_halfWindow_power_bound {q r : ℕ}
    (hq : 2 ≤ q) (hr : 0 < r) (length : ℕ) :
    resetProbability q r (length / 2) ≤
      (Real.exp (((q : ℝ) ^ r)⁻¹) * (q : ℝ) ^ resetSavingExponent q r) *
        ((q : ℝ) ^ length) ^ (-resetSavingExponent q r / 2) := by
  have h := halfWindow_lower_rpow_le hq length (resetSavingExponent q r)
    (resetSavingExponent_pos hq hr).le
  exact (resetProbability_power_bound hq hr (length / 2)).trans
    (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left h (Real.exp_pos (((q : ℝ) ^ r)⁻¹)).le)

end
end GelfondSarnak.Automata
