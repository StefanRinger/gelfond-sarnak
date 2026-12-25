module

public import GelfondSarnak.Transfer.PolynomialGridChoice
public import GelfondSarnak.Transfer.PolynomialRows.LocalEpsilonControl

@[expose] public section

/-! # Fixed local parameters for the common-polynomial transfer

The reference is the selected position in the last group. All choices,
including the epsilon cap, precede the scale and the digit weights.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter Targets TestGeometry Parameters

/-- Paper: b:mb-parameters, a fixed root exponent retaining all original transfer caps. -/
def polynomialTestPower (shape : LocalShape) (star : Fin shape.baseCount) (p : ℕ) : ℝ :=
  min (testNu shape.degree (primeProportion (shape.base star) p) (baseSeparation shape.base star))
    (min (1 / 1000) (testOmega shape.degree
      (primeProportion (shape.base star) p) (baseSeparation shape.base star) ^ 4))

/-- Paper: b:mb-parameters, the simultaneous root exponent is strictly positive. -/
theorem polynomialTestPower_pos (shape : LocalShape) (star : Fin shape.baseCount)
    (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star) :
    0 < polynomialTestPower shape star p := by
  have hlambda := primeProportion_pos (shape.base_ge_two star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (shape.base_ge_two star) p).2
  have hsep := baseSeparation_pos shape.base shape.base_ge_two star hindep
  have hnu := (testNu_bounds hs hlambda hsep).1
  have homega := (testOmega_bounds hs hlambda hlambda1 hsep).1
  exact lt_min hnu (lt_min (by norm_num) (pow_pos homega _))

/-- Paper: b:mb-parameters, the frequency range and both epsilon caps hold at once. -/
theorem polynomialTestPower_bounds (shape : LocalShape) (star : Fin shape.baseCount) (p : ℕ) :
    polynomialTestPower shape star p ≤
      testNu shape.degree (primeProportion (shape.base star) p) (baseSeparation shape.base star) ∧
    polynomialTestPower shape star p ≤ 1 / 1000 ∧
    polynomialTestPower shape star p ≤
      testOmega shape.degree (primeProportion (shape.base star) p) (baseSeparation shape.base star) ^ 4 := by
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- The selected reference always lies in the last original group. -/
def polynomialReference (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) : LocalLabel shape :=
  (⟨shape.groups - 1, by rcases shape.groups_one_or_two with h | h <;> omega⟩, ⟨star, position⟩)

/-- Paper: b:local-window, b:mb-parameters. The actual fixed data use one retained original position
and the original bottom exponents. -/
def polynomialFixed (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star)
    (beta length badBound : ℝ) (hbeta : (1 / 10 : ℝ) ≤ beta) (hbad : 0 < badBound)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) beta a + 1 < length) :
    LocalFixed shape where
  heightScale := bottomExponent star shape.degree
    (testRho shape.degree (primeProportion (shape.base star) p))
    (testAlpha shape.degree (primeProportion (shape.base star) p)) beta
  heightScale_pos a := by
    have hlambda := primeProportion_pos (shape.base_ge_two star) hp hpdvd
    have hrho := testRho_pos hs hlambda
    have halpha := (testAlpha_bounds hs hlambda (primeProportion_bounds (shape.base_ge_two star) p).2).1
    have hdegree : (0 : ℝ) < shape.degree := by exact_mod_cast (show 0 < shape.degree by omega)
    unfold bottomExponent
    split_ifs <;> positivity
  windowLength := length
  windowLength_large := hlength
  testPower := polynomialTestPower shape star p
  testPower_pos := polynomialTestPower_pos shape star hs hindep hp hpdvd
  testPower_le := (polynomialTestPower_bounds shape star p).2.1.trans (by norm_num)
  reference := polynomialReference shape star position
  reference_last_group := by
    dsimp only [polynomialReference]
    rcases shape.groups_one_or_two with h | h <;> omega
  retained := {polynomialReference shape star position}
  reference_mem := Finset.mem_singleton_self _
  retained_group_base := by
    intro label h
    have heq := Finset.mem_singleton.mp h
    subst label
    exact ⟨rfl, rfl⟩
  massBound := 2
  massBound_pos := by norm_num
  badBound := badBound
  badBound_pos := hbad
  offsetBound := 1
  offsetBound_pos := by norm_num

/-- Paper: b:mb-parameters, the original local epsilon meets every imposed transfer cap, without
changing the local window theorem's construction. -/
theorem polynomialFixed_epsilon_bounds (shape : LocalShape) (star : Fin shape.baseCount)
    (position : Fin (shape.positionCount star)) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ star → ¬ MultiplicativelyDependent (shape.base a) (shape.base star))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star)
    (beta length badBound : ℝ) (hbeta : (1 / 10 : ℝ) ≤ beta) (hbad : 0 < badBound)
    (hlength : ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) beta a + 1 < length) :
    let fixed := polynomialFixed shape star position hs hindep hp hpdvd beta length badBound hbeta hbad hlength
    0 < localEpsilon fixed ∧
      localEpsilon fixed ≤ testNu shape.degree
        (primeProportion (shape.base star) p) (baseSeparation shape.base star) ∧
      localEpsilon fixed ≤ 1 / 1000 ∧
      localEpsilon fixed ≤ testOmega shape.degree
        (primeProportion (shape.base star) p) (baseSeparation shape.base star) ^ 4 ∧
      2 * localEpsilon fixed ≤ beta := by
  dsimp only
  let fixed := polynomialFixed shape star position hs hindep hp hpdvd beta length badBound hbeta hbad hlength
  have he := PolynomialRows.localEpsilon_le_testPower fixed hs
  have hb := polynomialTestPower_bounds shape star p
  have he1000 : localEpsilon fixed ≤ 1 / 1000 := he.trans hb.2.1
  exact ⟨localEpsilon_pos fixed, he.trans hb.1, he1000, he.trans hb.2.2, by linarith⟩

/-- The original choice `L_* = 10(s+3)/(b*zeta)` meets every lower endpoint whenever its fixed scale
product has the stated elementary bound. -/
theorem polynomial_windowLength_large {shape : LocalShape} (star : Fin shape.baseCount)
    (hs : 2 ≤ shape.degree) {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base star)
    {beta b zeta : ℝ} (hbeta : 0 ≤ beta) (hbetaUpper : beta ≤ degreeConstant shape.degree)
    (hb : 0 < b) (hzeta : 0 < zeta)
    (hsmall : b * zeta ≤ 1 / (degreeConstant shape.degree + 2)) :
    ∀ a, bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) beta a + 1 <
      10 * ((shape.degree : ℝ) + 3) / (b * zeta) := by
  have hlambda := primeProportion_pos (shape.base_ge_two star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (shape.base_ge_two star) p).2
  have hrho := testRho_pos hs hlambda
  have hrhosmall := testRho_small hs hlambda hlambda1
  have halpha := (testAlpha_bounds hs hlambda hlambda1).2
  have hidentity := testRho_identity hs (primeProportion (shape.base star) p)
  have hC := degreeConstant_pos hs
  have hsreal : (2 : ℝ) ≤ shape.degree := by exact_mod_cast hs
  have htop : degreeConstant shape.degree + 2 ≤ 1 / (b * zeta) := by
    apply (le_div_iff₀ (mul_pos hb hzeta)).mpr
    have hh := (le_div_iff₀ (by linarith : 0 < degreeConstant shape.degree + 2)).mp hsmall
    nlinarith
  intro a
  have hbottom : bottomExponent star shape.degree
      (testRho shape.degree (primeProportion (shape.base star) p))
      (testAlpha shape.degree (primeProportion (shape.base star) p)) beta a + 1 <
      degreeConstant shape.degree + 2 := by
    unfold bottomExponent
    split_ifs <;> nlinarith
  apply hbottom.trans
  apply lt_of_le_of_lt htop
  apply (div_lt_div_iff_of_pos_right (mul_pos hb hzeta)).mpr
  linarith

end GelfondSarnak.Transfer
