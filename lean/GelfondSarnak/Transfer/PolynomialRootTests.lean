module

public import GelfondSarnak.Transfer.PolynomialGrid

@[expose] public section

/-! # The upper tests give the root hypotheses of the local window theorem -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter Targets TestGeometry Parameters

/-- Paper: b:mb-upper, b:sp-root. Type-I coefficients satisfy all literal local root tests,
uniformly before the local polynomial is chosen. -/
theorem eventually_polynomial_typeI_roots {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {A epsilon : ℝ} (hA : 0 < A) (hepsilon : 0 < epsilon)
    (heps : epsilon ≤ 1 / 1000)
    (hnu : fixed.testPower ≤ testNu shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p) (baseSeparation shape.base fixed.reference.2.1)) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N),
      (∀ a, grid.lowerHeight a = ceilingHeight (localBaseRadix fixed epsilon N a) N
        (bottomExponent fixed.reference.2.1 shape.degree
          (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
          (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) (1 / 10) a)) →
      grid.targetModulus = selectedTargetModulus (shape.base fixed.reference.2.1)
        (actualRadixExponents shape.base fixed.reference.2.1 N epsilon fixed.reference.2.1) N
        (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) (1 / 10) →
      ∀ (datum : LocalDatum shape) (coefficient : ℝ),
      (∀ g, datum.leading g = coefficient) →
      datum.returnModulus = p ^ primeScaleHeight p N
        (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) →
      A ≤ coefficient → coefficient ≤ N ^
        (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p) / 1000) →
      LocalRootTests grid datum := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon,
    eventual_typeI_upper_tests shape.base shape.base_ge_two fixed.reference.2.1 hindep hs hp hpdvd hA]
    with N hN hgrid htests
  intro grid hlower htarget datum coefficient hleading hreturn hlow hhigh
  rw [LocalRootTests, if_neg (by omega : shape.degree ≠ 1)]
  intro group a height hheight hupper k l hk hl hlfreq
  have hfreq := Real.rpow_le_rpow_of_exponent_le hN.le hnu
  have hlzero : l ≠ 0 := by
    intro hz
    simp only [hz, Int.cast_zero, abs_zero] at hl
    norm_num at hl
  have h := htests (actualRadixExponents shape.base fixed.reference.2.1 N epsilon) epsilon
    (fun a => (hgrid a).2.2.2) heps (fun a => (hgrid a).2.1)
    a height coefficient k l
    (by simpa only [hlower a, polynomialGrid_radix] using hheight.le)
    hlow hhigh hlzero (hk.trans hfreq) (hlfreq.trans hfreq)
  convert h using 1
  congr 1
  simp only [localRootExpression, hreturn, hleading, htarget, polynomialGrid_radix, Nat.cast_pow]
  ring

/-- Paper: b:mb-upper, b:sp-root. Outside the single original Type-II exceptional set, both group
cases discharge the complete local root tests. -/
theorem eventually_polynomial_typeII_roots {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) (p : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hnu : fixed.testPower ≤ testNu shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p) (baseSeparation shape.base fixed.reference.2.1)) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed epsilon N),
      (∀ a, grid.lowerHeight a = ceilingHeight (localBaseRadix fixed epsilon N a) N
        (bottomExponent fixed.reference.2.1 shape.degree
          (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
          (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
          (degreeConstant shape.degree) a)) →
      grid.targetModulus = selectedTargetModulus (shape.base fixed.reference.2.1)
        (actualRadixExponents shape.base fixed.reference.2.1 N epsilon fixed.reference.2.1) N
        (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
        (degreeConstant shape.degree) →
      ∀ (datum : LocalDatum shape) (A first second : ℝ),
      (∀ g, datum.leading g = A * (if g = fixed.reference.1 then second else first) ^ shape.degree) →
      datum.returnModulus = p ^ primeScaleHeight p N
        (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) →
      ¬ upperFailure
        (paperUpperSystem shape.base (actualRadixExponents shape.base fixed.reference.2.1 N epsilon)
          fixed.reference.2.1 shape.degree p N A)
        (retainedHeightCap epsilon fixed.windowLength)
        (N ^ testNu shape.degree (primeProportion (shape.base fixed.reference.2.1) p)
          (baseSeparation shape.base fixed.reference.2.1)) (N ^ (-(1 / 2 : ℝ))) first second →
      LocalRootTests grid datum := by
  have hlength : 0 ≤ fixed.windowLength := by
    have := fixed.windowLength_large fixed.reference.2.1
    have := fixed.heightScale_pos fixed.reference.2.1
    linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventual_actual_grid_geometry shape.base shape.base_ge_two fixed.reference.2.1 hepsilon hlength]
    with N hN hgrid
  intro grid hlower htarget datum A first second hleading hreturn hgood
  rw [LocalRootTests, if_neg (by omega : shape.degree ≠ 1)]
  intro group a height hheight hupper k l hk hl hlfreq
  have hfreq := Real.rpow_le_rpow_of_exponent_le hN.le hnu
  have hlzero : l ≠ 0 := by
    intro hz
    simp only [hz, Int.cast_zero, abs_zero] at hl
    norm_num at hl
  have h := actual_upper_tests_of_not_failure shape.base fixed.reference.2.1 shape.degree p
    N A epsilon fixed.windowLength (by linarith) (fun a => (hgrid a).2.2.2.2)
    first second hgood (decide (group = fixed.reference.1)) a height
    (by simpa only [paperUpperSystem, hlower a, polynomialGrid_radix] using hheight.le)
    (by simpa only [polynomialGrid_upperHeight, polynomialGrid_radix] using hupper)
    k l hlzero (hk.trans hfreq) (hlfreq.trans hfreq)
  convert h using 1
  congr 1
  simp only [localRootExpression, hreturn, hleading, htarget, polynomialGrid_radix,
    Nat.cast_pow, typeIIRootPhase]
  by_cases hg : group = fixed.reference.1
  · simp only [hg, ite_true, decide_true]
    ring
  · simp only [hg, ite_false, decide_false, Bool.false_eq_true, ite_true]
    ring

end GelfondSarnak.Transfer
