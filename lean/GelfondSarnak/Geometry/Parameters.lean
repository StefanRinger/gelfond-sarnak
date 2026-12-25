module

public import GelfondSarnak.Geometry.Separation

@[expose] public section

/-! # The fixed quantitative parameters of the common-polynomial geometry -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

/-- Paper: b:mb-parameters. -/
def degreeConstant (s : ℕ) : ℝ := 10 ^ 6 * (s : ℝ) ^ 3 * 2 ^ s

/-- Paper: b:mb-parameters. -/
def modulusConstant (t s : ℕ) : ℝ := 10 * ((t : ℝ) + 1) * (degreeConstant s + 2)

/-- Paper: b:mb-parameters. -/
def testRho (s : ℕ) (lambda : ℝ) : ℝ := lambda / (10 ^ 4 * (s : ℝ))

/-- Paper: b:mb-parameters. -/
def testAlpha (s : ℕ) (lambda : ℝ) : ℝ := lambda * testRho s lambda / 8

/-- Paper: b:mb-parameters. -/
def testNu (s : ℕ) (lambda separation : ℝ) : ℝ :=
  min (min (testAlpha s lambda / 100) (separation / 1000))
    (testRho s lambda / (10 ^ 4 * 2 ^ s))

/-- Paper: b:mb-parameters. -/
def testOmega (s : ℕ) (lambda separation : ℝ) : ℝ :=
  testNu s lambda separation / (10 ^ 8 * (s : ℝ) ^ 2 * 4 ^ s)

/-- Paper: b:mb-parameters. -/
theorem testRho_pos {s : ℕ} (hs : 2 ≤ s) {lambda : ℝ} (hlambda : 0 < lambda) :
    0 < testRho s lambda := by
  unfold testRho
  positivity

/-- Paper: b:mb-parameters. -/
theorem testRho_identity {s : ℕ} (hs : 2 ≤ s) (lambda : ℝ) :
    10000 * (s : ℝ) * testRho s lambda = lambda := by
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  unfold testRho
  norm_num
  field_simp

/-- Paper: b:mb-parameters. -/
theorem testRho_small {s : ℕ} (hs : 2 ≤ s) {lambda : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) :
    testRho s lambda ≤ 1 / 20000 := by
  have hrho := testRho_pos hs hlambda
  have heq := testRho_identity hs lambda
  have hsreal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  nlinarith

/-- Paper: b:mb-parameters. -/
theorem testAlpha_bounds {s : ℕ} (hs : 2 ≤ s) {lambda : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) :
    0 < testAlpha s lambda ∧ testAlpha s lambda ≤ testRho s lambda / 8 := by
  have hrho := testRho_pos hs hlambda
  unfold testAlpha
  constructor
  · positivity
  · nlinarith

/-- Paper: b:mb-parameters. Each of the three exact frequency-budget constraints is retained. -/
theorem testNu_bounds {s : ℕ} (hs : 2 ≤ s) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hseparation : 0 < separation) :
    0 < testNu s lambda separation ∧
      testNu s lambda separation ≤ testAlpha s lambda / 100 ∧
      testNu s lambda separation ≤ separation / 1000 ∧
      testNu s lambda separation ≤ testRho s lambda / (10000 * 2 ^ s) := by
  have hrho := testRho_pos hs hlambda
  have halpha : 0 < testAlpha s lambda := by unfold testAlpha; positivity
  unfold testNu
  constructor
  · positivity
  constructor
  · exact (min_le_left _ _).trans (min_le_left _ _)
  constructor
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · norm_num

/-- Paper: b:mb-parameters. The small local scale is bounded by the prime scale. -/
theorem testOmega_bounds {s : ℕ} (hs : 2 ≤ s) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hseparation : 0 < separation) :
    0 < testOmega s lambda separation ∧
      testOmega s lambda separation ≤ testNu s lambda separation ∧
      testNu s lambda separation < testAlpha s lambda ∧
      testOmega s lambda separation ≤ testRho s lambda ∧
      testOmega s lambda separation ≤ 1 := by
  obtain ⟨hnu0, hnua, hnusep, hnurho⟩ := testNu_bounds hs hlambda hseparation
  obtain ⟨halpha0, halpha⟩ := testAlpha_bounds hs hlambda hlambda1
  have hrho := testRho_pos hs hlambda
  have hrhosmall := testRho_small hs hlambda hlambda1
  have hsreal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hfour : (1 : ℝ) ≤ 4 ^ s := one_le_pow₀ (by norm_num)
  have hden : 1 ≤ (10 : ℝ) ^ 8 * (s : ℝ) ^ 2 * 4 ^ s := by nlinarith [sq_nonneg (s : ℝ)]
  have homega0 : 0 < testOmega s lambda separation := by unfold testOmega; positivity
  have homeganu : testOmega s lambda separation ≤ testNu s lambda separation := by
    unfold testOmega
    exact div_le_self hnu0.le hden
  refine ⟨homega0, homeganu, ?_, ?_, ?_⟩ <;> nlinarith

/-- Paper: b:mb-commonmodulus. The paper's fourth-power grid restriction leaves a much larger prime
gap. -/
theorem common_prime_gap_budget {s : ℕ} (hs : 2 ≤ s) {lambda separation epsilon : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hseparation : 0 < separation)
    (hepsilon : epsilon ≤ testOmega s lambda separation ^ 4) :
    epsilon + 2 * (s : ℝ) * testRho s lambda + 3 * testRho s lambda ≤ lambda / 10 ∧
      2 * testRho s lambda ≤ lambda / 10 := by
  obtain ⟨homega0, homeganu, hnua, homegarho, homega1⟩ :=
    testOmega_bounds hs hlambda hlambda1 hseparation
  have hsq : testOmega s lambda separation ^ 2 ≤ testOmega s lambda separation := by nlinarith
  have hpow : testOmega s lambda separation ^ 4 ≤ testOmega s lambda separation := by
    nlinarith [sq_nonneg (testOmega s lambda separation),
      mul_self_le_mul_self (sq_nonneg (testOmega s lambda separation)) hsq]
  have hepsrho : epsilon ≤ testRho s lambda := hepsilon.trans (hpow.trans homegarho)
  have heq := testRho_identity hs lambda
  have hrho := testRho_pos hs hlambda
  have hsreal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  constructor <;> nlinarith

/-- Paper: b:mb-upper. The Type-I upper coefficient exponent is strictly negative. -/
theorem typeI_upper_exponent_budget {s : ℕ} (hs : 2 ≤ s) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hseparation : 0 < separation) :
    testAlpha s lambda / 1000 + testNu s lambda separation - (s : ℝ) * testRho s lambda ≤
      -((s : ℝ) * testRho s lambda) / 2 := by
  obtain ⟨halpha0, halpha⟩ := testAlpha_bounds hs hlambda hlambda1
  obtain ⟨hnu0, hnua, hnusep, hnurho⟩ := testNu_bounds hs hlambda hseparation
  have hrho := testRho_pos hs hlambda
  have hsreal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  nlinarith

end GelfondSarnak.TestGeometry
