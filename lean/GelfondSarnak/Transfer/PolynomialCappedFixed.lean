module

public import GelfondSarnak.Transfer.PolynomialAuxiliaryDegree

@[expose] public section

/-! # The auxiliary row slack is imposed before the original epsilon is selected -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter Targets TestGeometry Parameters PolynomialRows

/-- Decrease the fixed root frequency exponent by an additional positive cap. -/
def withLocalTestCap {shape : LocalShape} (fixed : LocalFixed shape)
    (cap : ℝ) (hcap : 0 < cap) : LocalFixed shape :=
  { fixed with
    testPower := min fixed.testPower cap
    testPower_pos := lt_min fixed.testPower_pos hcap
    testPower_le := (min_le_left _ _).trans fixed.testPower_le }

/-- Paper: b:mb-parameters, b:sp-avoid. Both the original geometry slack and the auxiliary row slack
are fixed before epsilon and the exceptional-set budget are chosen. -/
def polynomialCappedFixed (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) (length cap : ℝ) (hcap : 0 < cap)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length) :
    LocalFixed shape :=
  let seed := withLocalTestCap
    (polynomialFixed shape star position hs hindep hp hpdvd
      (polynomialBeta shape) length 1 (polynomialBeta_bounds shape hs).1 (by norm_num) hlength) cap hcap
  withLocalBudgets seed 2 (polynomialBadBudget shape (localEpsilon seed) length) 1
    (by norm_num) (polynomialBadBudget_pos _ _ _) (by norm_num)

/-- Paper: b:mb-parameters, b:sp-avoid. The actual original epsilon obeys every geometry cap and the
additional auxiliary row cap simultaneously. -/
theorem polynomialCappedFixed_epsilon_bounds (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) (length cap : ℝ) (hcap : 0 < cap)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length) :
    let fixed := polynomialCappedFixed shape star position hs hindep hp hpdvd length cap hcap hlength
    0 < localEpsilon fixed ∧
      localEpsilon fixed ≤ testNu shape.degree
        (primeProportion (shape.base star) p) (baseSeparation shape.base star) ∧
      localEpsilon fixed ≤ 1 / 1000 ∧
      localEpsilon fixed ≤ testOmega shape.degree
        (primeProportion (shape.base star) p) (baseSeparation shape.base star) ^ 4 ∧
      localEpsilon fixed ≤ cap ∧ 2 * localEpsilon fixed ≤ polynomialBeta shape := by
  dsimp only
  let fixed := polynomialCappedFixed shape star position hs hindep hp hpdvd length cap hcap hlength
  have he := localEpsilon_le_testPower fixed hs
  have hbase : fixed.testPower ≤ polynomialTestPower shape star p := min_le_left _ _
  have hecap : localEpsilon fixed ≤ cap := he.trans (min_le_right _ _)
  have hb := polynomialTestPower_bounds shape star p
  have he1000 : localEpsilon fixed ≤ 1 / 1000 := he.trans (hbase.trans hb.2.1)
  exact ⟨localEpsilon_pos fixed, he.trans (hbase.trans hb.1), he1000,
    he.trans (hbase.trans hb.2.2), hecap, by have := (polynomialBeta_bounds shape hs).1; linarith⟩

/-- Paper: b:sp-avoid, b:sp-marg. Capping the row slack does not lose the fixed original
exceptional-set budget. -/
theorem polynomialCappedFixed_badBound (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) (length cap : ℝ) (hcap : 0 < cap)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length)
    {outerMass : ℝ} (houter : outerMass ≤ 2) :
    let fixed := polynomialCappedFixed shape star position hs hindep hp hpdvd length cap hcap hlength
    288 * (Fintype.card (LocalLabel shape) : ℝ) *
      retainedHeightCap (localEpsilon fixed) fixed.windowLength * outerMass ≤ fixed.badBound := by
  dsimp only [polynomialCappedFixed]
  rw [localEpsilon_withLocalBudgets]
  exact polynomialBadBudget_covers shape _ _ houter

end GelfondSarnak.Transfer
