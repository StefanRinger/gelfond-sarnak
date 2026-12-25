module

public import GelfondSarnak.Transfer.PolynomialCappedFixed

@[expose] public section

/-! # The complete fixed polynomial-transfer configuration

The actual group-dependent beta is retained. The auxiliary row cap is imposed before the original
epsilon is selected, and the final finite measure budgets are then installed using the proved budget
independence of that epsilon. All fields required by the local hypotheses in both cases follow from
this construction.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Transfer
open Targets TestGeometry Parameters PolynomialRows

/-- Paper: b:mb-parameters. The actual one-group configuration
uses the prescribed Type-I beta. -/
theorem polynomialBeta_eq_typeI {shape : LocalShape} (hgroups : shape.groups = 1) :
    polynomialBeta shape = (1 / 10 : ℝ) := by
  unfold polynomialBeta
  exact if_pos hgroups

/-- Paper: b:mb-parameters. The actual two-group configuration
uses the prescribed Type-II beta at the original degree. -/
theorem polynomialBeta_eq_typeII {shape : LocalShape} (hgroups : shape.groups = 2) :
    polynomialBeta shape = degreeConstant shape.degree := by
  unfold polynomialBeta
  exact if_neg (by omega : shape.groups ≠ 1)

/-- Paper: b:mb-parameters, b:sp-avoid, b:window-tree.
The literal fixed configuration uses the selected original reference,
the actual beta, the prescribed window length, and the fourth power of
the independently fixed auxiliary row slack. -/
def polynomialConfiguration (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (cutoff : ℕ) (hcutoff : shape.degree ≤ cutoff)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) (length : ℝ)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length) :
    LocalFixed shape :=
  polynomialCappedFixed shape star position hs hindep hp hpdvd length (rowOmega cutoff ^ 4)
    (pow_pos (rowOmega_bounds (shape.degree_pos.trans hcutoff)).1 4) hlength

/-- The proved structural fields of the actual fixed construction, with
all geometry budgets stated at its original selected reference. -/
structure PolynomialConfigurationFacts (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (cutoff p : ℕ) (length : ℝ)
    (fixed : LocalFixed shape) : Prop where
  reference_eq : fixed.reference = polynomialReference shape star position
  reference_base_eq : fixed.reference.2.1 = star
  retained_eq : fixed.retained = {fixed.reference}
  massBound_eq : fixed.massBound = 2
  offsetBound_eq : fixed.offsetBound = 1
  windowLength_eq : fixed.windowLength = length
  windowLength_pos : 0 < fixed.windowLength
  heightScale_eq : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 shape.degree
    (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
    (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
    (polynomialBeta shape) a
  prime_dvd_reference : p ∣ shape.base fixed.reference.2.1
  independent_reference : ∀ a, a ≠ fixed.reference.2.1 →
    ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1)
  testPower_eq : fixed.testPower = min (polynomialTestPower shape star p) (rowOmega cutoff ^ 4)
  testPower_le_nu : fixed.testPower ≤ testNu shape.degree
    (primeProportion (shape.base fixed.reference.2.1) p)
    (baseSeparation shape.base fixed.reference.2.1)
  testPower_le_thousandth : fixed.testPower ≤ (1 / 1000 : ℝ)
  testPower_le_omega_fourth : fixed.testPower ≤ testOmega shape.degree
    (primeProportion (shape.base fixed.reference.2.1) p)
    (baseSeparation shape.base fixed.reference.2.1) ^ 4
  testPower_le_row_fourth : fixed.testPower ≤ rowOmega cutoff ^ 4
  epsilon_pos : 0 < localEpsilon fixed
  epsilon_le_testPower : localEpsilon fixed ≤ fixed.testPower
  epsilon_le_nu : localEpsilon fixed ≤ testNu shape.degree
    (primeProportion (shape.base fixed.reference.2.1) p)
    (baseSeparation shape.base fixed.reference.2.1)
  epsilon_le_thousandth : localEpsilon fixed ≤ (1 / 1000 : ℝ)
  epsilon_le_omega_fourth : localEpsilon fixed ≤ testOmega shape.degree
    (primeProportion (shape.base fixed.reference.2.1) p)
    (baseSeparation shape.base fixed.reference.2.1) ^ 4
  epsilon_le_row_fourth : localEpsilon fixed ≤ rowOmega cutoff ^ 4
  twice_epsilon_le_beta : 2 * localEpsilon fixed ≤ polynomialBeta shape
  badBound_eq : fixed.badBound =
    polynomialBadBudget shape (localEpsilon fixed) fixed.windowLength
  badBound_covers : 576 * (Fintype.card (LocalLabel shape) : ℝ) *
    retainedHeightCap (localEpsilon fixed) fixed.windowLength ≤ fixed.badBound

/-- Paper: b:mb-parameters, b:sp-avoid, b:sp-marg, b:window-tree.
The explicit configuration has every structural field needed by the
original Type-I and Type-II local-hypothesis statements. Its singleton
retention, mass-two budget, complete exceptional budget, root exponents,
and both fourth-power epsilon caps are proved simultaneously. -/
theorem polynomialConfiguration_facts (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (cutoff : ℕ) (hcutoff : shape.degree ≤ cutoff)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) (length : ℝ)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) (polynomialBeta shape) a + 1 < length) :
    PolynomialConfigurationFacts shape star position cutoff p length
      (polynomialConfiguration shape star position hs cutoff hcutoff hindep hp hpdvd length hlength) := by
  let fixed := polynomialConfiguration shape star position hs cutoff hcutoff hindep hp hpdvd length hlength
  have hbase : fixed.testPower ≤ polynomialTestPower shape star p := min_le_left _ _
  have hrow : fixed.testPower ≤ rowOmega cutoff ^ 4 := min_le_right _ _
  have htest := polynomialTestPower_bounds shape star p
  have he := localEpsilon_le_testPower fixed hs
  have hsmall : localEpsilon fixed ≤ (1 / 1000 : ℝ) := he.trans (hbase.trans htest.2.1)
  have hbeta := (polynomialBeta_bounds shape hs).1
  have hbad := polynomialCappedFixed_badBound shape star position hs hindep hp hpdvd
    length (rowOmega cutoff ^ 4) (pow_pos (rowOmega_bounds (shape.degree_pos.trans hcutoff)).1 4)
    hlength (outerMass := 2) le_rfl
  refine {
    reference_eq := rfl
    reference_base_eq := rfl
    retained_eq := rfl
    massBound_eq := rfl
    offsetBound_eq := rfl
    windowLength_eq := rfl
    windowLength_pos := ?_
    heightScale_eq := fun _ => rfl
    prime_dvd_reference := hpdvd
    independent_reference := hindep
    testPower_eq := rfl
    testPower_le_nu := hbase.trans htest.1
    testPower_le_thousandth := hbase.trans htest.2.1
    testPower_le_omega_fourth := hbase.trans htest.2.2
    testPower_le_row_fourth := hrow
    epsilon_pos := localEpsilon_pos fixed
    epsilon_le_testPower := he
    epsilon_le_nu := he.trans (hbase.trans htest.1)
    epsilon_le_thousandth := hsmall
    epsilon_le_omega_fourth := he.trans (hbase.trans htest.2.2)
    epsilon_le_row_fourth := he.trans hrow
    twice_epsilon_le_beta := by linarith
    badBound_eq := ?_
    badBound_covers := ?_ }
  · have hpos := fixed.heightScale_pos fixed.reference.2.1
    have hlarge := fixed.windowLength_large fixed.reference.2.1
    linarith
  · dsimp only [fixed, polynomialConfiguration, polynomialCappedFixed]
    rw [localEpsilon_withLocalBudgets]
    rfl
  · change 576 * (Fintype.card (LocalLabel shape) : ℝ) *
        retainedHeightCap (localEpsilon fixed) fixed.windowLength ≤ fixed.badBound
    change 288 * (Fintype.card (LocalLabel shape) : ℝ) *
        retainedHeightCap (localEpsilon fixed) fixed.windowLength * 2 ≤ fixed.badBound at hbad
    calc
      576 * (Fintype.card (LocalLabel shape) : ℝ) *
          retainedHeightCap (localEpsilon fixed) fixed.windowLength =
        288 * (Fintype.card (LocalLabel shape) : ℝ) *
          retainedHeightCap (localEpsilon fixed) fixed.windowLength * 2 := by ring
      _ ≤ fixed.badBound := hbad

/-- Paper: b:mb-parameters. The proved configuration fields give
the literal Type-I bottom exponents on the original one-group shape. -/
theorem PolynomialConfigurationFacts.heightScale_typeI {shape : LocalShape}
    {star : Fin shape.baseCount} {position : Fin (shape.positionCount star)}
    {cutoff p : ℕ} {length : ℝ} {fixed : LocalFixed shape}
    (facts : PolynomialConfigurationFacts shape star position cutoff p length fixed)
    (hgroups : shape.groups = 1) :
    ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 shape.degree
      (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) (1 / 10 : ℝ) a := by
  simpa only [polynomialBeta_eq_typeI hgroups] using facts.heightScale_eq

/-- Paper: b:mb-parameters. The proved configuration fields give
the literal Type-II bottom exponents on the original two-group shape. -/
theorem PolynomialConfigurationFacts.heightScale_typeII {shape : LocalShape}
    {star : Fin shape.baseCount} {position : Fin (shape.positionCount star)}
    {cutoff p : ℕ} {length : ℝ} {fixed : LocalFixed shape}
    (facts : PolynomialConfigurationFacts shape star position cutoff p length fixed)
    (hgroups : shape.groups = 2) :
    ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 shape.degree
      (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      (degreeConstant shape.degree) a := by
  simpa only [polynomialBeta_eq_typeII hgroups] using facts.heightScale_eq

end GelfondSarnak.Transfer
