module

public import GelfondSarnak.Geometry.UpperGrid
public import GelfondSarnak.Parameters.ActualGridBands

@[expose] public section

/-! # The polynomial transfer uses the literal grid of the local window theorem

Both logarithmic floors, both selected-height ceilings, and the common
multiple are retained exactly in the target structure.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter Targets TestGeometry Parameters

/-- Paper: b:mb-parameters, the second floor is exactly the radix in the local window theorem. -/
theorem polynomialGrid_radix {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) :
    localBaseRadix fixed epsilon N a =
      shape.base a ^ actualRadixExponents shape.base fixed.reference.2.1 N epsilon a := by
  rw [localBaseRadix_eq_repeated]
  rfl

/-- Paper: b:mb-targetrange, the selected radix is unchanged by its second floor. -/
theorem polynomialGrid_selected_radix {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) :
    localBaseRadix fixed epsilon N fixed.reference.2.1 = localRadix fixed epsilon N := by
  rw [localBaseRadix_eq_repeated, repeatedRadix_selected (shape.base_ge_two _),
    localRadix_eq_selected]

/-- Paper: b:mb-parameters, the upper endpoint is the same natural ceiling. -/
theorem polynomialGrid_upperHeight {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) :
    localUpperHeight fixed epsilon N a =
      ceilingHeight (localBaseRadix fixed epsilon N a) N fixed.windowLength := by
  simp only [localUpperHeight, ceilingHeight, Real.logb, Int.ceil_toNat]

/-- Paper: b:mb-commonmodulus, the actual lower modulus in each base. -/
def polynomialBottomModuli {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (a : Fin shape.baseCount) : ℕ :=
  localBaseRadix fixed epsilon N a ^
    ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)

/-- Paper: b:mb-parameters, the exact lower and retained heights form a valid local grid. -/
def polynomialGrid {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N alpha beta : ℝ) (L : ℕ) (hN : 1 < N)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (hscale : 2 ≤ beta * Real.logb (localRadix fixed epsilon N : ℝ) N)
    (hstar : fixed.heightScale fixed.reference.2.1 = beta + alpha)
    (hL : 1 ≤ L) : LocalGrid fixed epsilon N where
  lowerHeight a := ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)
  lowerHeight_pos a := by
    have hlog : 0 < Real.logb (localBaseRadix fixed epsilon N a : ℝ) N := by
      exact div_pos (Real.log_pos hN)
        (Real.log_pos (by exact_mod_cast hQ a))
    exact Nat.one_le_ceil_iff.mpr (mul_pos (fixed.heightScale_pos a) hlog)
  lowerHeight_near a := by
    obtain ⟨hl, hu⟩ := ceilingHeight_bounds (hQ a) hN.le (fixed.heightScale_pos a).le
    rw [abs_of_nonneg (by simpa only [Real.logb] using sub_nonneg.mpr hl)]
    have hs : (0 : ℝ) ≤ shape.degree := Nat.cast_nonneg _
    simp only [Real.logb] at hu
    linarith
  retainedHeight := selectedHeight (localRadix fixed epsilon N) N alpha beta
  retainedHeight_pos := selectedHeight_pos
    (by simpa only [polynomialGrid_selected_radix] using hQ fixed.reference.2.1)
    hN.le ha hb hscale
  retainedHeight_le := by
    simp only [hstar, polynomialGrid_selected_radix, selectedHeight]
    exact Nat.sub_le _ _
  commonModulus := L * bottomLCM (polynomialBottomModuli fixed epsilon N)
  commonModulus_pos := by
    apply Nat.mul_pos hL
    apply bottomLCM_pos
    intro a
    exact pow_pos (by have := hQ a; omega) _
  lowerModulus_dvd a :=
    (bottom_dvd_lcm (polynomialBottomModuli fixed epsilon N) a).trans (dvd_mul_left _ _)

/-- Paper: b:mb-targetrange, positivity of the selected height follows from the actual radix-size
bound. -/
theorem polynomialGrid_target_scale {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon N beta : ℝ} (hN : 1 < N)
    (hQ : 2 ≤ localRadix fixed epsilon N)
    (hQsize : (localRadix fixed epsilon N : ℝ) ≤ N ^ epsilon)
    (hbudget : 2 * epsilon ≤ beta) :
    2 ≤ beta * Real.logb (localRadix fixed epsilon N : ℝ) N := by
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlogQ : 0 < Real.log (localRadix fixed epsilon N : ℝ) :=
    Real.log_pos (by exact_mod_cast hQ)
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < localRadix fixed epsilon N by omega)) hQsize
  rw [Real.log_rpow (by linarith : 0 < N)] at hlog
  rw [Real.logb, ← mul_div_assoc, le_div_iff₀ hlogQ]
  nlinarith [mul_le_mul_of_nonneg_right hbudget hlogN.le]

/-- Paper: b:mb-parameters, one threshold supplies every numeric input of the exact grid
constructor. -/
theorem eventually_polynomialGrid_scales {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon beta : ℝ} (hepsilon : 0 < epsilon) (hbudget : 2 * epsilon ≤ beta) :
    ∀ᶠ N : ℝ in atTop,
      1 < N ∧ (∀ a, 2 ≤ localBaseRadix fixed epsilon N a) ∧
        2 ≤ beta * Real.logb (localRadix fixed epsilon N : ℝ) N := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon]
    with N hN hgrid
  have hQ (a) : 2 ≤ localBaseRadix fixed epsilon N a := by
    rw [localBaseRadix_eq_repeated]
    exact le_trans (by norm_num) (hgrid a).2.2.1
  refine ⟨hN, hQ, polynomialGrid_target_scale fixed hN ?_ ?_ hbudget⟩
  · simpa only [polynomialGrid_selected_radix] using hQ fixed.reference.2.1
  · have hh := (hgrid fixed.reference.2.1).2.1
    rwa [repeatedRadix_selected (shape.base_ge_two _), ← localRadix_eq_selected] at hh

/-- Paper: b:mb-commonmodulus, the grid lower moduli are exactly those of the arithmetic
selection. -/
theorem polynomialBottomModuli_eq {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N rho alpha beta : ℝ)
    (hheight : ∀ a, fixed.heightScale a =
      bottomExponent fixed.reference.2.1 shape.degree rho alpha beta a) :
    polynomialBottomModuli fixed epsilon N = bottomModuli shape.base
      (actualRadixExponents shape.base fixed.reference.2.1 N epsilon)
      fixed.reference.2.1 shape.degree N rho alpha beta := by
  funext a
  simp only [polynomialBottomModuli, bottomModuli, hheight, polynomialGrid_radix]

/-- Paper: b:mb-targetrange, the local target modulus equals the selected modulus. -/
theorem polynomialGrid_targetModulus {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N alpha beta : ℝ) (L : ℕ) (hN : 1 < N)
    (hQ : ∀ a, 2 ≤ localBaseRadix fixed epsilon N a)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (hscale : 2 ≤ beta * Real.logb (localRadix fixed epsilon N : ℝ) N)
    (hstar : fixed.heightScale fixed.reference.2.1 = beta + alpha) (hL : 1 ≤ L) :
    (polynomialGrid fixed epsilon N alpha beta L hN hQ ha hb hscale hstar hL).targetModulus =
      selectedTargetModulus (shape.base fixed.reference.2.1)
        (actualRadixExponents shape.base fixed.reference.2.1 N epsilon fixed.reference.2.1)
        N alpha beta := by
  change _ ^ selectedHeight _ N alpha beta = _
  rw [← polynomialGrid_selected_radix fixed epsilon N, polynomialGrid_radix]
  rfl

end GelfondSarnak.Transfer
