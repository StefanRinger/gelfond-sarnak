import GelfondSarnak.Transfer.PolynomialDyadicCuts
import GelfondSarnak.Transfer.PolynomialDigitWeightPhase
import GelfondSarnak.Arithmetic.FirstTerms

/-! # Elementary bounds for the small dyadic blocks and large-block rescaling

These bounds keep the unit weight free of logarithmic losses. The
coefficient and position exponents are rescaled only by fixed factors,
before any particular polynomial or frequency is chosen.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets Arithmetic

/-- Paper: a:weight-transfer. Every positive original interval
has at most twice its real scale many integer points. -/
theorem summationInterval_card_le_two_scale {X : ℝ} (hX : 1 ≤ X)
    (interval : SummationInterval X) : (interval.indices.card : ℝ) ≤ 2 * X := by
  have hcard : interval.indices.card ≤ ⌊2 * X⌋₊ := by
    have h := Finset.card_le_card (fun n hn => interval.mem_factor_range hX hn)
    simpa using h
  exact (by exact_mod_cast hcard : (interval.indices.card : ℝ) ≤ ⌊2 * X⌋₊).trans
    (Nat.floor_le (by linarith))

/-- Paper: a:weight-transfer. A bounded summand has the
literal cardinality bound on every residue-filtered original interval. -/
theorem progression_interval_trivial_bound {X W : ℝ} (hX : 1 ≤ X) (hW : 0 ≤ W)
    (f : ℕ → ℂ) (interval : SummationInterval X) (weight : ArithmeticWeight)
    (hbound : ∀ n ∈ interval.indices, ‖(weight.value n : ℂ) * f n‖ ≤ W)
    (d : ℕ) (a : ZMod d) :
    ‖progressionWeightedIntervalSum f interval weight d a‖ ≤ 2 * X * W := by
  let selected := interval.indices.filter (fun n : ℕ => (n : ZMod d) = a)
  have hcardNat : selected.card ≤ interval.indices.card :=
    Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).1)
  have hcardReal : (selected.card : ℝ) ≤ interval.indices.card := by
    exact_mod_cast hcardNat
  have hcard : (selected.card : ℝ) ≤ 2 * X :=
    hcardReal.trans (summationInterval_card_le_two_scale hX interval)
  calc
    _ ≤ ∑ n ∈ selected, ‖(weight.value n : ℂ) * f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ selected, W := Finset.sum_le_sum
      (fun n hn => hbound n (Finset.mem_filter.mp hn).1)
    _ = (selected.card : ℝ) * W := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hW

/-- Paper: a:weight-transfer. The original unit weight has
norm at most one, including its prescribed zero value at the origin. -/
theorem norm_unit_arithmeticWeight_le_one (n : ℕ) :
    ‖(ArithmeticWeight.value .unit n : ℂ)‖ ≤ 1 := by
  simp only [ArithmeticWeight.value]
  split_ifs <;> norm_num

/-- Paper: a:weight-transfer. All five original arithmetic
weights obey a common elementary bound on a positive initial range. -/
theorem norm_arithmeticWeight_le_log {N : ℝ} (hN : 1 ≤ N)
    (weight : ArithmeticWeight) (n : ℕ) (hn : (n : ℝ) ≤ 2 * N) :
    ‖(weight.value n : ℂ)‖ ≤ 1 + Real.log (2 * N) := by
  have hlog : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  cases weight with
  | unit => exact (norm_unit_arithmeticWeight_le_one n).trans (by linarith)
  | prime =>
      simp only [ArithmeticWeight.value]
      split_ifs <;> norm_num <;> linarith
  | vonMangoldt =>
      exact coreWeight_norm_le hN .vonMangoldt (Or.inr (Or.inr rfl)) n hn
  | moebius =>
      exact coreWeight_norm_le hN .moebius (Or.inl rfl) n hn
  | liouville =>
      exact coreWeight_norm_le hN .liouville (Or.inr (Or.inl rfl)) n hn

/-- Paper: b:glob-frequency-bookkeeping. Above global scale two,
the logarithm can absorb the elementary small-block weight bound with a
fixed constant. -/
theorem one_add_log_le_two_log_six {N : ℝ} (hN : 2 ≤ N) :
    1 + Real.log (2 * N) ≤ 2 * Real.log (2 * N) ^ 6 := by
  have hlogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlogFour : 1 ≤ Real.log (4 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  have hlog : 1 ≤ Real.log (2 * N) :=
    hlogFour.trans (Real.log_le_log (by norm_num) (by linarith))
  have hpower : Real.log (2 * N) ≤ Real.log (2 * N) ^ 6 := by
    calc
      _ = 1 * Real.log (2 * N) := (one_mul _).symm
      _ ≤ Real.log (2 * N) ^ 5 * Real.log (2 * N) :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hlog) (zero_le_one.trans hlog)
      _ = _ := (pow_succ _ 5).symm
  linarith

/-- Paper: b:glob-coefficient-uniformity. The original global
small exponent is halved before applying the large dyadic block estimate. -/
theorem half_exponent_le_large_block {N X epsilon : ℝ}
    (hN : 0 ≤ N) (hX : N ^ (1 / 2 : ℝ) ≤ X) (hepsilon : 0 ≤ epsilon) :
    N ^ (epsilon / 2) ≤ X ^ epsilon := by
  calc
    _ = (N ^ (1 / 2 : ℝ)) ^ epsilon := by
      rw [← Real.rpow_mul hN]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hN _) hX hepsilon

/-- Paper: b:glob-coefficient-uniformity. Every lower coefficient
at the full scale fits the fixed doubled exponent on a large dyadic block. -/
theorem coefficient_power_le_large_block {N X coefficientPower : ℝ}
    (hN : 0 ≤ N) (hX : N ^ (1 / 2 : ℝ) ≤ X) (hpower : 0 ≤ coefficientPower) :
    N ^ coefficientPower ≤ X ^ (2 * coefficientPower) := by
  calc
    _ = (N ^ (1 / 2 : ℝ)) ^ (2 * coefficientPower) := by
      rw [← Real.rpow_mul hN]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hN _) hX (by positivity)

end GelfondSarnak.Transfer
