module

public import GelfondSarnak.Transfer.PolynomialFixed
public import GelfondSarnak.Transfer.LocalBudgetIndependence

@[expose] public section

/-! # The complete fixed choice has no epsilon-budget circularity -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter Targets TestGeometry Parameters

/-- Paper: b:mb-parameters, the original target height scale for Type I and Type II. -/
def polynomialBeta (shape : LocalShape) : ℝ :=
  if shape.groups = 1 then 1 / 10 else degreeConstant shape.degree

/-- Paper: b:mb-parameters, both prescribed group cases have the required fixed beta range. -/
theorem polynomialBeta_bounds (shape : LocalShape) (hs : 2 ≤ shape.degree) :
    (1 / 10 : ℝ) ≤ polynomialBeta shape ∧ polynomialBeta shape ≤ degreeConstant shape.degree := by
  have hC := degreeConstant_ge_one hs
  unfold polynomialBeta
  split_ifs <;> constructor <;> linarith

/-- A fixed exceptional-set budget chosen after the geometry-only epsilon. -/
def polynomialBadBudget (shape : LocalShape) (epsilon length : ℝ) : ℝ :=
  1 + 576 * (Fintype.card (LocalLabel shape) : ℝ) * retainedHeightCap epsilon length

/-- The selected exceptional budget is positive, including degenerate auxiliary caps. -/
theorem polynomialBadBudget_pos (shape : LocalShape) (epsilon length : ℝ) :
    0 < polynomialBadBudget shape epsilon length := by
  unfold polynomialBadBudget
  positivity

/-- Paper: b:sp-avoid, b:sp-marg. The budget absorbs the complete original finite union and the
mass-two margin. -/
theorem polynomialBadBudget_covers (shape : LocalShape) (epsilon length : ℝ)
    {outerMass : ℝ} (houter : outerMass ≤ 2) :
    288 * (Fintype.card (LocalLabel shape) : ℝ) * retainedHeightCap epsilon length * outerMass ≤
      polynomialBadBudget shape epsilon length := by
  have hh := mul_le_mul_of_nonneg_left houter
    (show 0 ≤ 288 * (Fintype.card (LocalLabel shape) : ℝ) * retainedHeightCap epsilon length by positivity)
  unfold polynomialBadBudget
  nlinarith

/-- Paper: b:mb-parameters. The final fixed record uses the actual beta and a sufficient original
exceptional-set budget. Its epsilon is chosen on the identical geometry with budget one first. -/
def polynomialSelectedFixed (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) (length : ℝ)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length) :
    LocalFixed shape :=
  let seed := polynomialFixed shape star position hs hindep hp hpdvd
    (polynomialBeta shape) length 1 (polynomialBeta_bounds shape hs).1 (by norm_num) hlength
  withLocalBudgets seed 2 (polynomialBadBudget shape (localEpsilon seed) length) 1
    (by norm_num) (polynomialBadBudget_pos _ _ _) (by norm_num)

/-- Paper: b:window-tree, b:mb-parameters. The final exceptional-set budget leaves the original
epsilon exactly unchanged. -/
theorem polynomialSelectedFixed_epsilon (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) (length : ℝ)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length) :
    localEpsilon (polynomialSelectedFixed shape star position hs hindep hp hpdvd length hlength) =
      localEpsilon (polynomialFixed shape star position hs hindep hp hpdvd
        (polynomialBeta shape) length 1 (polynomialBeta_bounds shape hs).1 (by norm_num) hlength) := by
  exact localEpsilon_withLocalBudgets _ _ _ _ _ _ _

/-- Paper: b:mb-parameters. The chosen original epsilon satisfies every transfer cap, including the
selected-height positivity budget. -/
theorem polynomialSelectedFixed_epsilon_bounds (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) (length : ℝ)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length) :
    let fixed := polynomialSelectedFixed shape star position hs hindep hp hpdvd length hlength
    0 < localEpsilon fixed ∧
      localEpsilon fixed ≤ testNu shape.degree
        (primeProportion (shape.base star) p) (baseSeparation shape.base star) ∧
      localEpsilon fixed ≤ 1 / 1000 ∧
      localEpsilon fixed ≤ testOmega shape.degree
        (primeProportion (shape.base star) p) (baseSeparation shape.base star) ^ 4 ∧
      2 * localEpsilon fixed ≤ polynomialBeta shape := by
  dsimp only
  rw [polynomialSelectedFixed_epsilon]
  exact polynomialFixed_epsilon_bounds shape star position hs hindep hp hpdvd
    (polynomialBeta shape) length 1 (polynomialBeta_bounds shape hs).1 (by norm_num) hlength

/-- Paper: b:sp-avoid, b:sp-marg. The complete original union constant is bounded by the fixed
exceptional budget using the final, unchanged epsilon. -/
theorem polynomialSelectedFixed_badBound (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) (length : ℝ)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length)
    {outerMass : ℝ} (houter : outerMass ≤ 2) :
    let fixed := polynomialSelectedFixed shape star position hs hindep hp hpdvd length hlength
    288 * (Fintype.card (LocalLabel shape) : ℝ) *
      retainedHeightCap (localEpsilon fixed) fixed.windowLength * outerMass ≤ fixed.badBound := by
  dsimp only
  rw [polynomialSelectedFixed_epsilon]
  exact polynomialBadBudget_covers shape _ _ houter

/-- Paper: b:mb-parameters. The rounded bottom heights lie under the same fixed cap as the complete
original upper windows. -/
theorem eventually_polynomial_lowerHeight_cap {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N),
      (∀ a, grid.lowerHeight a = ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) →
      ∀ a, grid.lowerHeight a ≤ retainedHeightCap epsilon fixed.windowLength := by
  have hlength : 0 ≤ fixed.windowLength := by
    have := fixed.windowLength_large fixed.reference.2.1
    have := fixed.heightScale_pos fixed.reference.2.1
    linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_actual_grid_geometry shape.base shape.base_ge_two fixed.reference.2.1 hepsilon hlength]
    with N hN hgrid
  intro grid hlower a
  rw [hlower a, polynomialGrid_radix]
  apply (ceilingHeight_mono (by have := (hgrid a).2.1; omega) hN.le
    (show fixed.heightScale a ≤ fixed.windowLength by linarith [fixed.windowLength_large a])).trans
  exact (hgrid a).2.2.2.2

end GelfondSarnak.Transfer
