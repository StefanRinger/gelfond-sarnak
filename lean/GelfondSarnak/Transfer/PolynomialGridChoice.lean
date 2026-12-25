module

public import GelfondSarnak.Transfer.PolynomialGrid
public import GelfondSarnak.Geometry.ModulusSize

@[expose] public section

/-! # The common inverse multiplier and the actual local grid are chosen together -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter Targets TestGeometry Parameters

/-- Paper: b:mb-commonmodulus, b:sp-root. The actual return modulus satisfies the original local
bound. -/
theorem polynomial_returnModulus_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {p : ℕ} (hp : p.Prime)
    (hpdvd : p ∣ shape.base fixed.reference.2.1) {N : ℝ} (hN : 1 ≤ N) :
    ((p ^ primeScaleHeight p N (testRho shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p)) : ℕ) : ℝ) ≤ N ^ (19 / 25 : ℝ) := by
  have hlambda := primeProportion_pos (shape.base_ge_two _) hp hpdvd
  have hlambda1 := (primeProportion_bounds (shape.base_ge_two fixed.reference.2.1) p).2
  apply (primeScale_bounds hp.two_le hN (testRho_pos hs hlambda).le).2.trans
  apply Real.rpow_le_rpow_of_exponent_le hN
  have hh := testRho_small hs hlambda hlambda1
  linarith

/-- Paper: b:mb-commonmodulus, b:mb-parameters. For every sufficiently large scale the literal local
grid and the common inverse multiplier exist together, with every original divisibility and the
polynomial size bound. -/
theorem eventually_exists_polynomialGrid {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {epsilon beta : ℝ} (hepsilon : 0 < epsilon) (heps : epsilon ≤ 1 / 1000)
    (hepsomega : epsilon ≤ testOmega shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p) (baseSeparation shape.base fixed.reference.2.1) ^ 4)
    (hbeta : (1 / 10 : ℝ) ≤ beta) (hbetaUpper : beta ≤ degreeConstant shape.degree)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 shape.degree
      (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta a) :
    ∀ᶠ N : ℝ in atTop,
      let R := p ^ primeScaleHeight p N
        (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      let M := polynomialBottomModuli fixed epsilon N
      ∃ (L : ℕ) (grid : LocalGrid fixed epsilon N),
        1 ≤ L ∧ L ≤ R ∧
        (∀ a, grid.lowerHeight a = ceilingHeight (localBaseRadix fixed epsilon N a) N (fixed.heightScale a)) ∧
        grid.retainedHeight = selectedHeight (localRadix fixed epsilon N) N
          (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta ∧
        grid.commonModulus = L * bottomLCM M ∧
        grid.targetModulus = selectedTargetModulus (shape.base fixed.reference.2.1)
          (actualRadixExponents shape.base fixed.reference.2.1 N epsilon fixed.reference.2.1) N
          (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta ∧
        Nat.ModEq R (L * (bottomLCM M / M fixed.reference.2.1)) 1 ∧
        R ∣ grid.commonModulus / R ∧
        grid.commonModulus ∣ (grid.commonModulus / R) ^ 2 ∧
        (∀ a, a ≠ fixed.reference.2.1 → M a ∣ grid.commonModulus / R) ∧
        (grid.commonModulus : ℝ) ≤ N ^ modulusConstant shape.baseCount shape.degree ∧
        (R : ℝ) ≤ N ^ (19 / 25 : ℝ) := by
  have hlambda := primeProportion_pos (shape.base_ge_two _) hp hpdvd
  have hlambda1 := (primeProportion_bounds (shape.base_ge_two fixed.reference.2.1) p).2
  have halpha := (testAlpha_bounds hs hlambda hlambda1).1
  have hsep := baseSeparation_pos shape.base shape.base_ge_two fixed.reference.2.1 hindep
  have hstar : fixed.heightScale fixed.reference.2.1 = beta +
      testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p) := by
    simpa only [bottomExponent, ite_true] using hheight fixed.reference.2.1
  filter_upwards [eventually_polynomialGrid_scales fixed hepsilon (by linarith : 2 * epsilon ≤ beta),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon]
    with N hscales hgrid
  dsimp only
  have hM := polynomialBottomModuli_eq fixed epsilon N _ _ beta hheight
  obtain ⟨L, hL, hLR, hmod, hdiv, hRdiv, hsquare, hforeign⟩ :=
    exists_scaled_common_modulus shape.base
      (actualRadixExponents shape.base fixed.reference.2.1 N epsilon) shape.base_ge_two
      (fun a => (hgrid a).2.2.2) fixed.reference.2.1 hs hp hpdvd hscales.1.le hbeta hsep
      hepsomega (fun a => (hgrid a).2.1)
  let grid := polynomialGrid fixed epsilon N
    (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta L
    hscales.1 hscales.2.1 halpha.le (by linarith) hscales.2.2 hstar hL
  refine ⟨L, grid, hL, hLR, (fun _ => rfl), rfl, rfl,
    polynomialGrid_targetModulus fixed _ _ _ _ _ _ _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_,
    polynomial_returnModulus_bound fixed hs hp hpdvd hscales.1.le⟩
  · rwa [hM]
  · change _ ∣ (L * bottomLCM (polynomialBottomModuli fixed epsilon N)) / _
    rwa [hM]
  · change L * bottomLCM (polynomialBottomModuli fixed epsilon N) ∣
      (L * bottomLCM (polynomialBottomModuli fixed epsilon N) / _) ^ 2
    rwa [hM]
  · intro a ha
    change polynomialBottomModuli fixed epsilon N a ∣
      (L * bottomLCM (polynomialBottomModuli fixed epsilon N)) / _
    rw [hM]
    exact hforeign a ha
  · change ((L * bottomLCM (polynomialBottomModuli fixed epsilon N) : ℕ) : ℝ) ≤ _
    rw [hM]
    simpa only [Fintype.card_fin] using scaled_common_modulus_size shape.base
      (actualRadixExponents shape.base fixed.reference.2.1 N epsilon) shape.base_ge_two
      (fun a => (hgrid a).2.2.2) fixed.reference.2.1 hs hp hpdvd hscales.1.le
      (by linarith : 0 ≤ beta) hbetaUpper hsep hepsomega (fun a => (hgrid a).2.1) hLR

end GelfondSarnak.Transfer
