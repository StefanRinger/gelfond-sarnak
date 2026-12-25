module

public import GelfondSarnak.Transfer.PolynomialRows.HeightBounds

@[expose] public section

/-! The genuine polynomial constraints satisfy all size inputs of the completed common weight
calculation. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters

/-- Paper: b:sp-avoid. Every coordinate of one original row has its assigned row radius. -/
def constraintRadius {κ : Type*} (order : κ → ℕ) (degree : ℕ) (N : ℝ)
    (a : ConstraintLabel order) : ℝ := N ^ (-((weightH degree * order a.1 : ℕ) : ℝ))

/-- The exact polynomial-row scale choice satisfies the smallness condition of the common
weight calculation. -/
theorem rowZeta_weight_margin {degree B stages stage : ℕ}
    (hdegree : 1 ≤ degree) (hB : degree + 10 ≤ B)
    {terminal : ℝ} (hterminal : 0 < terminal)
    (hterminalBound : terminal ≤ rowTau degree stages / (10000 * B * rowHeightExponent degree B))
    (hstage : stage ≤ stages) :
    rowZeta degree B stages terminal stage ≤ rowTau degree stage / (1000 * B * weightF degree B) := by
  have hB1 : 1 ≤ B := by omega
  have hp := weight_parameters_pos hdegree hB
  have hF : (0 : ℝ) < weightF degree B := by exact_mod_cast hp.2.2.2.1
  have hBR : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hFK : (weightF degree B : ℝ) ≤ rowHeightExponent degree B := by
    exact_mod_cast (show weightF degree B ≤ rowHeightExponent degree B by unfold rowHeightExponent; omega)
  have hden : 1000 * (B : ℝ) * weightF degree B ≤ 10000 * B * rowHeightExponent degree B := by
    nlinarith [mul_le_mul_of_nonneg_left hFK hBR.le]
  exact (rowZeta_small hdegree hB1 hterminal.le hterminalBound hstage).trans
    (div_le_div_of_nonneg_left (rowTau_pos hdegree stage).le (by positivity) hden)

/-- Every actual radius is positive on a positive scale. -/
theorem constraintRadius_pos {κ : Type*} (order : κ → ℕ) (degree : ℕ)
    {N : ℝ} (hN : 0 < N) (a : ConstraintLabel order) : 0 < constraintRadius order degree N a :=
  Real.rpow_pos_of_pos hN _

/-- The smallest allowed common radius bounds every actual row radius. -/
theorem constraintRadius_lower {κ : Type*} (order : κ → ℕ) (degree : ℕ)
    {N : ℝ} (hN : 1 ≤ N) (horder : ∀ a, order a ≤ degree) (a : ConstraintLabel order) :
    N ^ (-((weightH degree * degree : ℕ) : ℝ)) ≤ constraintRadius order degree N a := by
  apply Real.rpow_le_rpow_of_exponent_le hN
  apply neg_le_neg
  exact_mod_cast Nat.mul_le_mul_left (weightH degree) (horder a.1)

/-- The same original threshold bounds all positive-order row radii by one quarter. -/
theorem eventually_constraintRadius_quarter {κ : Type*} (order : κ → ℕ)
    (degree : ℕ) (hdegree : 1 ≤ degree) (horder : ∀ a, 1 ≤ order a) :
    ∀ᶠ N : ℝ in atTop, ∀ a : ConstraintLabel order, constraintRadius order degree N a ≤ 1 / 4 := by
  have hH : (0 : ℝ) < weightH degree := by
    have hd : 0 < degree := by omega
    have hn : 0 < weightH degree := by unfold weightH weightC; positivity
    exact_mod_cast hn
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_rpow_neg_le hH (by norm_num : (0 : ℝ) < 1 / 4)]
    with N hN hquarter
  intro a
  apply (show constraintRadius order degree N a ≤ N ^ (-(weightH degree : ℝ)) from ?_).trans hquarter
  apply Real.rpow_le_rpow_of_exponent_le hN
  apply neg_le_neg
  exact_mod_cast (show weightH degree ≤ weightH degree * order a.1 by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (weightH degree) (horder a.1))

/-- The enlarged denominator also lies below the local scale itself. -/
theorem constraintDenominator_le_scale {degree denominator : ℕ} (hdegree : 1 ≤ degree)
    {N : ℝ} (hN : 1 ≤ N) (hdenominator : (denominator : ℝ) ≤ N ^ (rowOmega degree ^ 4)) :
    (constraintDenominator degree denominator : ℝ) ≤ N := by
  apply (constraintDenominator_bound hdegree hN hdenominator).trans
  calc
    _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN
      ((rowOmega_cube_le hdegree).trans (rowOmega_bounds hdegree).2)
    _ = _ := Real.rpow_one N

/-- Paper: b:sp-avoid.
The actual positive integer coordinate multipliers satisfy the exact
common weight budget from the selected denominator and `D₀` height. -/
theorem constraintCoordinates_multiplier_bound {κ : Type*} (order : κ → ℕ)
    (degree denominator D M : ℕ) (hdegree : 1 ≤ degree)
    (hdenominator : 1 ≤ denominator) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (horder : ∀ a, order a ≤ degree) (hMD : M ∣ D ^ 2)
    {N : ℝ} (hN : 1 ≤ N) (hdenominatorHeight : (denominator : ℝ) ≤ N ^ (rowOmega degree ^ 4))
    (hDHeight : (D : ℝ) ≤ N ^ ((weightC degree : ℝ) + 1)) (a : ConstraintLabel order) :
    ((constraintCoordinates order degree denominator D M hdenominator hD hM horder hMD).multiplier a : ℝ) ≤
      N ^ (((weightC degree : ℝ) + 3) * degree) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hb := constraintDenominator_le_scale hdegree hN hdenominatorHeight
  have hprod : (constraintDenominator degree denominator : ℝ) * D ≤ N ^ ((weightC degree : ℝ) + 2) := by
    calc
      _ ≤ N * N ^ ((weightC degree : ℝ) + 1) := mul_le_mul hb hDHeight (Nat.cast_nonneg _) hNpos.le
      _ = _ := by
        calc
          _ = N ^ (1 : ℝ) * N ^ ((weightC degree : ℝ) + 1) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hNpos]; congr 1; ring
  calc
    _ ≤ (((constraintDenominator degree denominator * D) ^ degree : ℕ) : ℝ) := by
      exact_mod_cast constraintCoordinates_multiplier_le order degree denominator D M hdegree hdenominator hD hM horder hMD a
    _ = ((constraintDenominator degree denominator : ℝ) * D) ^ degree := by push_cast; rfl
    _ ≤ (N ^ ((weightC degree : ℝ) + 2)) ^ degree := pow_le_pow_left₀ (by positivity) hprod _
    _ = N ^ (((weightC degree : ℝ) + 2) * degree) := rpow_nat_power hNpos.le _ _
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by nlinarith [Nat.cast_nonneg degree (α := ℝ)])

end
end GelfondSarnak.Transfer.PolynomialRows
