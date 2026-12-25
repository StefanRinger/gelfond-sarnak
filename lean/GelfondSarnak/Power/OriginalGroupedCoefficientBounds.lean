import GelfondSarnak.Power.OriginalColumnGrouping
import GelfondSarnak.Power.PolynomialModels
import GelfondSarnak.Power.FixedPositivePowerBounds
import GelfondSarnak.Parameters.Epsilon

/-! # Fixed bounds for the actual grouped power-column coefficients

The original generalized binomial products have a fixed positive minimum.
Actual normalized multipliers stay in the original quarter-to-four box.
The grouped coefficient lower bound reads the actual original group test;
the upper bound reads only the actual original integer frequency cutoff.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- The fixed binomial lower factor over the complete finite h/column family. -/
def originalColumnBinomialLower (c : ℝ) (d s : ℕ) : ℝ :=
  Parameters.positiveMinimum
    ((Finset.univ : Finset (Fin (d + 1) × Fin s)).toList.map
      (fun label => |originalPowerColumnBinomial c label.1.val (label.2.val + 1)|))

/-- The fixed binomial upper factor over the same original finite family. -/
def originalColumnBinomialUpper (c : ℝ) (d s : ℕ) : ℝ :=
  1 + ∑ label : Fin (d + 1) × Fin s,
    |originalPowerColumnBinomial c label.1.val (label.2.val + 1)|

/-- The fixed positive upper factor for all actual h powers of a normalized multiplier. -/
def originalColumnMultiplierUpper (c : ℝ) (d : ℕ) : ℝ :=
  1 + ∑ h : Fin (d + 1), quarterPowerUpper (c - (h.val : ℝ))

/-- The fixed upper factor for every actual grouped coefficient. -/
def originalGroupedCoefficientUpper (Group : Type*) [Fintype Group]
    (c : ℝ) (d s : ℕ) : ℝ :=
  1 + originalColumnBinomialUpper c d s * (Fintype.card Group : ℝ) *
    originalColumnMultiplierUpper c d

/-- Paper: b:sp-powerscales. Both actual generalized binomials in
an original column are nonzero for the nonintegral original exponent. -/
theorem originalPowerColumnBinomial_ne_zero {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (h column : ℕ) :
    originalPowerColumnBinomial c h column ≠ 0 := by
  exact mul_ne_zero (powerBinomial_ne_zero hc h)
    (powerBinomial_ne_zero (nonintegral_sub_nat hc h) (column - h))

/-- Paper: b:sp-powerscales. The true finite binomial lower factor
is strictly positive before all scales, rows and test frequencies. -/
theorem originalColumnBinomialLower_pos {c : ℝ}
    (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (d s : ℕ) :
    0 < originalColumnBinomialLower c d s := by
  apply Parameters.positiveMinimum_pos
  intro value hvalue
  obtain ⟨label, _, rfl⟩ := List.mem_map.mp hvalue
  exact abs_pos.mpr (originalPowerColumnBinomial_ne_zero hc _ _)

/-- Paper: b:sp-powerscales. The fixed binomial lower factor is
below the actual product in every h and every positive column. -/
theorem originalColumnBinomialLower_le {d s : ℕ} (c : ℝ)
    (h : Fin (d + 1)) (column : Fin s) :
    originalColumnBinomialLower c d s ≤ |originalPowerColumnBinomial c h.val (column.val + 1)| := by
  apply Parameters.positiveMinimum_le
  exact List.mem_map.mpr ⟨(h, column), by simp, rfl⟩

/-- Paper: b:sp-powerscales. The common binomial upper factor is
positive, including an empty positive-column family. -/
theorem originalColumnBinomialUpper_pos (c : ℝ) (d s : ℕ) :
    0 < originalColumnBinomialUpper c d s := by
  have hsum : 0 ≤ ∑ label : Fin (d + 1) × Fin s,
      |originalPowerColumnBinomial c label.1.val (label.2.val + 1)| :=
    Finset.sum_nonneg (fun label _ => abs_nonneg _)
  unfold originalColumnBinomialUpper
  linarith

/-- Paper: b:sp-powerscales. The fixed upper factor dominates
every original binomial product without selecting a different constant. -/
theorem originalColumnBinomial_le_upper {d s : ℕ} (c : ℝ)
    (h : Fin (d + 1)) (column : Fin s) :
    |originalPowerColumnBinomial c h.val (column.val + 1)| ≤ originalColumnBinomialUpper c d s := by
  have hsum := Finset.single_le_sum
    (fun label : Fin (d + 1) × Fin s => fun _ =>
      abs_nonneg (originalPowerColumnBinomial c label.1.val (label.2.val + 1)))
    (Finset.mem_univ (h, column))
  unfold originalColumnBinomialUpper
  linarith

/-- Paper: b:sp-powerscales. The finite multiplier upper factor
is positive before every actual normalized multiplier. -/
theorem originalColumnMultiplierUpper_pos (c : ℝ) (d : ℕ) :
    0 < originalColumnMultiplierUpper c d := by
  have hsum : 0 ≤ ∑ h : Fin (d + 1), quarterPowerUpper (c - (h.val : ℝ)) :=
    Finset.sum_nonneg (fun h _ => (quarterPowerUpper_pos _).le)
  unfold originalColumnMultiplierUpper
  linarith

/-- Paper: b:sp-powerscales. Every original normalized multiplier
power is bounded by the same fixed h-family constant. -/
theorem originalColumnMultiplier_power_le {d : ℕ} (c : ℝ) (h : Fin (d + 1))
    {ell : ℝ} (hlow : (1 / 4 : ℝ) ≤ ell) (hhigh : ell ≤ 4) :
    ell ^ (c - (h.val : ℝ)) ≤ originalColumnMultiplierUpper c d := by
  have hpow := (rpow_quarter_box hlow hhigh (c - (h.val : ℝ))).2
  have hsum := Finset.single_le_sum
    (fun h : Fin (d + 1) => fun _ => (quarterPowerUpper_pos (c - (h.val : ℝ))).le)
    (Finset.mem_univ h)
  unfold originalColumnMultiplierUpper
  linarith

/-- Paper: b:sp-powerscales. The common grouped upper constant is
strictly positive even when the original group family is empty. -/
theorem originalGroupedCoefficientUpper_pos (Group : Type*) [Fintype Group]
    (c : ℝ) (d s : ℕ) : 0 < originalGroupedCoefficientUpper Group c d s := by
  have hB := originalColumnBinomialUpper_pos c d s
  have hM := originalColumnMultiplierUpper_pos c d
  have hnonnegative := mul_nonneg
    (mul_nonneg hB.le (Nat.cast_nonneg (Fintype.card Group))) hM.le
  unfold originalGroupedCoefficientUpper
  linarith

/-- Paper: b:sp-powerscales. The actual grouped coefficient has a
uniform upper bound derived from the original frequency cutoff and the
original normalized multiplier box. -/
theorem originalPowerGroupedCoefficient_abs_le {Group : Type*} [Fintype Group]
    {d s : ℕ} (order : Fin (d + 1) → ℕ) (c : ℝ) (ell : Group → ℝ)
    (frequency : OriginalPowerRowLabel Group order → ℤ) {H : ℝ} (hH : 0 ≤ H)
    (hfrequency : ∀ row, |(frequency row : ℝ)| ≤ H)
    (hellLow : ∀ group, (1 / 4 : ℝ) ≤ ell group) (hellHigh : ∀ group, ell group ≤ 4)
    (column : Fin s) (h : Fin (d + 1)) :
    |originalPowerGroupedCoefficient order c ell frequency column h| ≤
      originalGroupedCoefficientUpper Group c d s * H := by
  have hB := originalColumnBinomialUpper_pos c d s
  have hM := originalColumnMultiplierUpper_pos c d
  have hsum : |∑ group : Group,
      (originalPowerColumnFrequency order frequency column h group : ℝ) *
        (ell group) ^ (c - (h.val : ℝ))| ≤
        (Fintype.card Group : ℝ) * (H * originalColumnMultiplierUpper c d) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _group : Group, H * originalColumnMultiplierUpper c d := by
        apply Finset.sum_le_sum
        intro group _
        have hell : 0 < ell group := lt_of_lt_of_le (by norm_num) (hellLow group)
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hell.le _)]
        exact mul_le_mul
          (originalPowerColumnFrequency_abs_le order frequency hH hfrequency column h group)
          (originalColumnMultiplier_power_le c h (hellLow group) (hellHigh group))
          (Real.rpow_nonneg hell.le _) hH
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold originalPowerGroupedCoefficient
  rw [abs_mul]
  calc
    _ ≤ originalColumnBinomialUpper c d s *
        ((Fintype.card Group : ℝ) * (H * originalColumnMultiplierUpper c d)) :=
      mul_le_mul (originalColumnBinomial_le_upper c h column) hsum (abs_nonneg _) hB.le
    _ ≤ originalGroupedCoefficientUpper Group c d s * H := by
      unfold originalGroupedCoefficientUpper
      nlinarith

/-- Paper: b:sp-powerscales. The actual original group-separation
test supplies the true leading h coefficient lower bound. The only
separation premise is the original real pair combination itself. -/
theorem originalPowerGroupedCoefficient_lower {Group : Type*} [Fintype Group]
    {d s : ℕ} (order : Fin (d + 1) → ℕ) (c : ℝ) (ell : Group → ℝ)
    (frequency : OriginalPowerRowLabel Group order → ℤ) (column : Fin s)
    (h : Fin (d + 1)) {eta : ℝ} (heta : 0 ≤ eta)
    (hseparation : eta ≤ |∑ group : Group,
      (originalPowerColumnFrequency order frequency column h group : ℝ) *
        (ell group) ^ (c - (h.val : ℝ))|) :
    originalColumnBinomialLower c d s * eta ≤
      |originalPowerGroupedCoefficient order c ell frequency column h| := by
  unfold originalPowerGroupedCoefficient
  rw [abs_mul]
  exact mul_le_mul (originalColumnBinomialLower_le c h column) hseparation heta (abs_nonneg _)

end GelfondSarnak.PowerTransfer
