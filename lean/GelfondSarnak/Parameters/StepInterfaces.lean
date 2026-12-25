module

public import GelfondSarnak.Parameters.FormalCoefficients
public import GelfondSarnak.Parameters.EpsilonMargins

@[expose] public section

/-! # Exact interfaces to the local root tests and rounded leaf exponents -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets Filter

/-- Paper: `b:sp-root`, the abstract mixed root predicate is exactly the corresponding original
local test. -/
theorem mixedRootNonresonance_of_localRootTests {shape : LocalShape} {fixed : LocalFixed shape}
    (hs : 2 ≤ shape.degree) {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N)
    (datum : LocalDatum shape) (hroot : LocalRootTests grid datum)
    (group : Fin shape.groups) (base : Fin shape.baseCount) (height : ℕ)
    (hlower : grid.lowerHeight base < height) (hupper : height ≤ localUpperHeight fixed epsilon N base) :
    MixedRootNonresonance N fixed.testPower
      ((datum.returnModulus : ℝ) ^ shape.degree * datum.leading group /
        (localBaseRadix fixed epsilon N base : ℝ) ^ height)
      (fun _ : Fin 1 => (datum.returnModulus : ℝ) ^ shape.degree * datum.leading fixed.reference.1 /
        (grid.targetModulus : ℝ)) := by
  simp only [LocalRootTests, if_neg (show shape.degree ≠ 1 by omega)] at hroot
  intro g i h hi hh hbound
  have hhroot := hroot group base height hlower hupper i h hi hh hbound
  convert hhroot using 1
  · congr 1
    ring
  · congr 1
    unfold localRootExpression
    ring

/-- Paper: `b:sp-inherit`, the selected multiplier gives exactly the new child step `D=A*l`. -/
theorem inherited_expression_mul (topDegree : ℕ) (h : ℤ) (C A modulus : ℝ) (l : ℕ) :
    (h : ℝ) * (C * A ^ topDegree / modulus) * (l : ℝ) ^ topDegree =
      (h : ℝ) * C * (A * (l : ℝ)) ^ topDegree / modulus := by
  rw [mul_pow]
  ring

/-- Paper: `b:sp-inherit`, the stronger selected gap also gives every smaller-frequency actual
exponent in the permitted interval. -/
theorem strong_inheritance_at_actual_exponent {groups : ℕ} {N tau actual : ℝ}
    (hN : 1 ≤ N) (hlower : tau / 2 ≤ actual) (hupper : actual ≤ tau)
    (beta : Fin groups → ℝ)
    (hstrong : ∀ g, ∀ h : ℤ, 1 ≤ |(h : ℝ)| → |(h : ℝ)| ≤ N ^ (tau / 10) →
      N ^ (-tau / 4) ≤ circleNorm ((h : ℝ) * beta g)) :
    ParentNonresonance N actual beta := by
  intro g h hpos hbound
  have hfrequency : |(h : ℝ)| ≤ N ^ (tau / 10) :=
    hbound.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  exact (Real.rpow_le_rpow_of_exponent_le hN (by linarith : -actual / 2 ≤ -tau / 4)).trans
    (hstrong g h hpos hfrequency)

/-- Paper: `b:window-tree`, the real logarithmic leaf exponent lies in its deterministic factor-two
interval. -/
theorem leaf_logarithmic_exponent_bounds {N Q epsilon : ℝ} (hN : 1 < N) (hQ : 0 < Q)
    (hlower : N ^ (epsilon / 2) ≤ Q) (hupper : Q ≤ N ^ epsilon) (F : ℕ) :
    epsilon * F ≤ Real.logb N (Q ^ (2 * F)) ∧
      Real.logb N (Q ^ (2 * F)) ≤ 2 * epsilon * F := by
  have hl := (Real.le_logb_iff_rpow_le hN hQ).2 hlower
  have hu := (Real.logb_le_iff_le_rpow hN hQ).2 hupper
  rw [Real.logb_pow]
  push_cast
  constructor
  · have hh := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 2 * F by positivity)
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2 * F by positivity)
    nlinarith

/-- Paper: `b:sp-inherit`, the true rounded leaf exponent inherits the required tests without
changing the common epsilon. -/
theorem leaf_inheritance_from_strong_tests {groups : ℕ} {N Q epsilon : ℝ}
    (hN : 1 < N) (hQ : 0 < Q) (hlower : N ^ (epsilon / 2) ≤ Q)
    (hupper : Q ≤ N ^ epsilon) (F : ℕ) (beta : Fin groups → ℝ)
    (hstrong : ∀ g, ∀ h : ℤ, 1 ≤ |(h : ℝ)| → |(h : ℝ)| ≤ N ^ ((2 * epsilon * F) / 10) →
      N ^ (-(2 * epsilon * F) / 4) ≤ circleNorm ((h : ℝ) * beta g)) :
    ParentNonresonance N (Real.logb N (Q ^ (2 * F))) beta := by
  have hh := leaf_logarithmic_exponent_bounds hN hQ hlower hupper F
  apply strong_inheritance_at_actual_exponent hN.le (by linarith : (2 * epsilon * F) / 2 ≤ Real.logb N (Q ^ (2 * F))) hh.2 beta hstrong

end GelfondSarnak.Parameters
