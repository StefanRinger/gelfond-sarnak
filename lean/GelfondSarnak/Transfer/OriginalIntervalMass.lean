module

public import GelfondSarnak.Transfer.OriginalPairSupport
public import GelfondSarnak.Transfer.OriginalWeightedMean

@[expose] public section

/-! # The original interval normalization and its exact endpoint mass -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets PolynomialRows

/-- Paper: b:sp-inner, b:sp-trans. An original integer interval
inside the real dyadic box has at most Y+1 points, including nonintegral
values of Y and the empty interval. -/
theorem originalInterval_length_le_real_scale {A : ℤ} {L : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hinterval : ∀ n ∈ Finset.range L,
      Y ≤ ((A + n : ℤ) : ℝ) ∧ ((A + n : ℤ) : ℝ) ≤ 2 * Y) :
    (L : ℝ) ≤ Y + 1 := by
  by_cases hL : L = 0
  · subst L
    simp only [Nat.cast_zero]
    linarith
  have hfirst := (hinterval 0 (Finset.mem_range.mpr (by omega))).1
  have hlast := (hinterval (L - 1) (Finset.mem_range.mpr (by omega))).2
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp only [Int.cast_add, Int.cast_natCast, Nat.cast_zero, add_zero, hcast] at hfirst hlast
  linarith

/-- Paper: b:sp-avoid. The actual interval-weight mean
keeps its precise one-plus-error bound before numerical mass budgeting. -/
theorem intervalWeight_mean_le_one_add (A : ℤ) (U : ℕ) (weight : ℤ → ℝ)
    {error : ℝ} (hmean : ‖intervalMean A U (fun u => (weight u : ℂ)) - 1‖ ≤ error) :
    Drawing.weightMean (intervalWeight A U weight) ≤ 1 + error := by
  rw [← intervalWeight_mean, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hmean
  have h := (abs_le.mp hmean).2
  linarith

/-- The unchanged mass 1/Y on every retained original interval point. -/
def originalIntervalMass {L : ℕ} (Y : ℝ) (bad : Finset ℕ) (n : Fin L) : ℝ :=
  if n.val ∈ bad then 0 else Y⁻¹

/-- The retained original interval mass is nonnegative. -/
theorem originalIntervalMass_nonneg {L : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (bad : Finset ℕ) (n : Fin L) :
    0 ≤ originalIntervalMass Y bad n := by
  unfold originalIntervalMass
  split_ifs <;> positivity

/-- Paper: b:sp-trans. Positive original mass means precisely
that the same original integer is outside the deleted bad set. -/
theorem originalIntervalMass_pos_iff {L : ℕ} {Y : ℝ} (hY : 0 < Y) (bad : Finset ℕ) (n : Fin L) :
    0 < originalIntervalMass Y bad n ↔ n.val ∉ bad := by
  unfold originalIntervalMass
  split_ifs <;> simp_all [inv_pos]

/-- Paper: b:sp-trans. The original total mass is bounded by
the actual integer length divided by Y, without replacing that length
by the real ambient scale. -/
theorem originalIntervalMass_sum_le {L : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (bad : Finset ℕ) :
    (∑ n : Fin L, originalIntervalMass Y bad n) ≤ (L : ℝ) / Y := by
  calc
    _ ≤ ∑ _n : Fin L, Y⁻¹ := by
      apply Finset.sum_le_sum
      intro n _
      unfold originalIntervalMass
      split_ifs
      · positivity
      · exact le_rfl
    _ = _ := by simp [div_eq_mul_inv]

/-- Paper: b:sp-trans. The real endpoint correction is at
most four thirds once Y is at least three. -/
theorem originalIntervalMass_sum_le_four_thirds {L : ℕ} {Y : ℝ}
    (hY : 3 ≤ Y) (hL : (L : ℝ) ≤ Y + 1) (bad : Finset ℕ) :
    (∑ n : Fin L, originalIntervalMass Y bad n) ≤ 4 / 3 := by
  have hYpos : 0 < Y := by linarith
  apply (originalIntervalMass_sum_le hYpos.le bad).trans
  apply (div_le_iff₀ hYpos).mpr
  linarith

/-- Paper: b:sp-trans. The actual original weight mean and
the original integer endpoint correction satisfy the fixed mass bound
two used in the polynomial local instance. -/
theorem originalIntervalPairData_mass_le_two {shape : LocalShape} {L U : ℕ} {Y : ℝ}
    (hY : 3 ≤ Y) (hL : (L : ℝ) ≤ Y + 1) (bad : Finset ℕ)
    (weight : Fin L → Fin U → ℝ) (hweight : ∀ n u, 0 ≤ weight n u)
    (datum : Fin L → Fin U → LocalDatum shape)
    (hmean : ∀ n : Fin L, n.val ∉ bad → Drawing.weightMean (weight n) ≤ 4 / 3) :
    (∑ i, (originalPairData (originalIntervalMass Y bad)
      (originalIntervalMass_nonneg (by linarith : 0 ≤ Y) bad) weight hweight datum).mass i) ≤ 2 := by
  have h := originalPairData_mass_le_constant (originalIntervalMass Y bad)
    (originalIntervalMass_nonneg (by linarith : 0 ≤ Y) bad) weight hweight datum
    (by norm_num : (0 : ℝ) ≤ 4 / 3) (originalIntervalMass_sum_le_four_thirds hY hL bad)
    (fun n hn => hmean n ((originalIntervalMass_pos_iff (by linarith : 0 < Y) bad n).mp hn))
  exact h.trans (by norm_num)

/-- Paper: b:sp-trans. Finite enumeration writes exactly
the original normalized interval sum after deleting its original bad
indices, without changing its normalization. -/
theorem originalIntervalMass_complex_sum {L : ℕ} (Y : ℝ) (bad : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n : Fin L, (originalIntervalMass Y bad n : ℂ) * f n.val) =
      (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range L, if n ∈ bad then 0 else f n := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  unfold originalIntervalMass
  split_ifs <;> simp

end GelfondSarnak.Transfer
