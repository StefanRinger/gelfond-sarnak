module

public import GelfondSarnak.Transfer.PolynomialConfiguration
public import GelfondSarnak.Transfer.PolynomialStageTruncation

@[expose] public section

/-! # An explicit common length and its actual fixed configuration

The length is selected from the complete finite scale family and the original geometry before any
local epsilon or exceptional-set budget. Its geometric part covers both prescribed beta values
simultaneously. The capped construction then supplies the actual fixed record and all its structural
facts without a configuration-existence premise.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets TestGeometry Parameters PolynomialRows

/-- A finite nonnegative budget for all original bottom endpoints at one beta. -/
def polynomialBottomWindowBudget (shape : LocalShape) (star : Fin shape.baseCount)
    (p : ℕ) (beta : ℝ) : ℝ :=
  ∑ a : Fin shape.baseCount, max 0
    (bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) beta a + 1)

/-- The common length pays the original input growth and both actual beta branches. -/
def polynomialConcreteWindowLength {Stage : Type*} [Fintype Stage]
    (shape : LocalShape) (star : Fin shape.baseCount) (p : ℕ)
    (coefficientExponent kappa : ℝ) (zeta : Stage → ℝ) : ℝ :=
  polynomialStageTruncationLength shape.degree coefficientExponent kappa zeta + 1 +
    polynomialBottomWindowBudget shape star p (1 / 10 : ℝ) +
    polynomialBottomWindowBudget shape star p (degreeConstant shape.degree)

/-- Paper: b:mb-parameters, b:sp-pol. The explicit finite geometric
budget dominates every original bottom endpoint, including its extra one. -/
theorem polynomialBottomWindowBudget_bounds (shape : LocalShape)
    (star : Fin shape.baseCount) (p : ℕ) (beta : ℝ) :
    0 ≤ polynomialBottomWindowBudget shape star p beta ∧
      ∀ a, bottomExponent star shape.degree
        (testRho shape.degree (primeProportion (shape.base star) p))
        (testAlpha shape.degree (primeProportion (shape.base star) p)) beta a + 1 ≤
          polynomialBottomWindowBudget shape star p beta := by
  constructor
  · exact Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  · intro a
    apply (le_max_right 0 _).trans
    exact Finset.single_le_sum
      (f := fun b : Fin shape.baseCount => max (0 : ℝ)
        (bottomExponent star shape.degree
          (testRho shape.degree (primeProportion (shape.base star) p))
          (testAlpha shape.degree (primeProportion (shape.base star) p)) beta b + 1))
      (fun _ _ => le_max_left (0 : ℝ) _) (Finset.mem_univ a)

/-- Paper: b:mb-parameters, b:sp-pol, b:glob-coefficient-uniformity.
The common length is positive, has the full uniform truncation reserve
at every fixed stage, and strictly exceeds every bottom endpoint for
both beta equals one tenth and beta equals the original degree constant. -/
theorem polynomialConcreteWindowLength_bounds {Stage : Type*} [Fintype Stage]
    (shape : LocalShape) (star : Fin shape.baseCount) (p : ℕ)
    {coefficientExponent kappa : ℝ}
    (hcoefficient : 0 ≤ coefficientExponent) (hkappa : 0 ≤ kappa)
    (zeta : Stage → ℝ) (hzeta : ∀ stage, 0 < zeta stage) :
    let length := polynomialConcreteWindowLength shape star p coefficientExponent kappa zeta
    0 < length ∧
      (∀ stage, polynomialStageTruncationExponent shape.degree coefficientExponent kappa <
        zeta stage * length) ∧
      ∀ beta : ℝ, beta = (1 / 10 : ℝ) ∨ beta = degreeConstant shape.degree →
        ∀ a, bottomExponent star shape.degree
          (testRho shape.degree (primeProportion (shape.base star) p))
          (testAlpha shape.degree (primeProportion (shape.base star) p)) beta a + 1 < length := by
  dsimp only
  have hgrowth := polynomialStageTruncationLength_bounds shape.degree hcoefficient hkappa zeta hzeta
  have hfirst := polynomialBottomWindowBudget_bounds shape star p (1 / 10 : ℝ)
  have hsecond := polynomialBottomWindowBudget_bounds shape star p (degreeConstant shape.degree)
  have hlength : 0 < polynomialConcreteWindowLength shape star p coefficientExponent kappa zeta := by
    unfold polynomialConcreteWindowLength
    linarith [hgrowth.1, hfirst.1, hsecond.1]
  have hgrowthLe : polynomialStageTruncationLength shape.degree coefficientExponent kappa zeta ≤
      polynomialConcreteWindowLength shape star p coefficientExponent kappa zeta := by
    unfold polynomialConcreteWindowLength
    linarith [hfirst.1, hsecond.1]
  refine ⟨hlength, ?_, ?_⟩
  · intro stage
    exact (hgrowth.2 stage).trans_le (mul_le_mul_of_nonneg_left hgrowthLe (hzeta stage).le)
  · intro beta hbeta a
    rcases hbeta with rfl | rfl
    · have hbottom := hfirst.2 a
      unfold polynomialConcreteWindowLength
      linarith [hgrowth.1, hsecond.1]
    · have hbottom := hsecond.2 a
      unfold polynomialConcreteWindowLength
      linarith [hgrowth.1, hfirst.1]

/-- Paper: b:mb-parameters, b:sp-avoid, b:sp-pol,
b:glob-coefficient-uniformity. The explicit length constructs the actual
fixed polynomial configuration, its complete structural facts, and the
uniform original-input window reserve simultaneously. The local epsilon
and bad budget are selected only inside the final existing construction. -/
theorem exists_polynomial_concrete_configuration {Stage : Type*} [Fintype Stage]
    (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (cutoff : ℕ) (hcutoff : shape.degree ≤ cutoff)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star)
    (coefficientExponent kappa : ℝ)
    (hcoefficient : 0 ≤ coefficientExponent) (hkappa : 0 ≤ kappa)
    (zeta : Stage → ℝ) (hzeta : ∀ stage, 0 < zeta stage) :
    ∃ length : ℝ, 0 < length ∧
      ∃ hlength : ∀ a, bottomExponent star shape.degree
        (testRho shape.degree (primeProportion (shape.base star) p))
        (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length,
      let fixed := polynomialConfiguration shape star position hs cutoff hcutoff hindep hp hpdvd length hlength
      PolynomialConfigurationFacts shape star position cutoff p length fixed ∧
        ∀ stage, polynomialStageTruncationExponent shape.degree coefficientExponent kappa <
          zeta stage * fixed.windowLength := by
  let length := polynomialConcreteWindowLength shape star p coefficientExponent kappa zeta
  have hlengthBounds := polynomialConcreteWindowLength_bounds shape star p hcoefficient hkappa zeta hzeta
  have hbeta : polynomialBeta shape = (1 / 10 : ℝ) ∨
      polynomialBeta shape = degreeConstant shape.degree := by
    unfold polynomialBeta
    split_ifs <;> simp
  have hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length :=
    hlengthBounds.2.2 (polynomialBeta shape) hbeta
  refine ⟨length, hlengthBounds.1, hlength, ?_, ?_⟩
  · exact polynomialConfiguration_facts shape star position hs cutoff hcutoff hindep hp hpdvd length hlength
  · intro stage
    exact hlengthBounds.2.1 stage

end GelfondSarnak.Transfer
