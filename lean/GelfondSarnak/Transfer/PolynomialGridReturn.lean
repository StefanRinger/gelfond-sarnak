module

public import GelfondSarnak.Transfer.PolynomialGridChoice

@[expose] public section

/-!
# Exact return divisibility exported from the original polynomial grid

The original grid-existence statement is unchanged. The prime-exponent
geometry already used in its construction proves square divisibility of
the selected bottom modulus. Consequently the natural quotient `M₀ / R₀`
is an exact positive factor, rather than a rounded real quotient.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter Targets TestGeometry Parameters

/-- Paper: b:mb-commonmodulus. The actual return modulus squared divides the actual selected bottom
modulus. This exports the prime-gap calculation. -/
theorem eventually_polynomial_return_square_dvd_bottom {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {epsilon beta : ℝ} (hepsilon : 0 < epsilon)
    (hepsomega : epsilon ≤ testOmega shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p)
      (baseSeparation shape.base fixed.reference.2.1) ^ 4)
    (hbeta : (1 / 10 : ℝ) ≤ beta)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 shape.degree
      (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta a) :
    ∀ᶠ N : ℝ in atTop,
      (p ^ primeScaleHeight p N (testRho shape.degree
        (primeProportion (shape.base fixed.reference.2.1) p))) ^ 2 ∣
          polynomialBottomModuli fixed epsilon N fixed.reference.2.1 := by
  have hlambda := primeProportion_pos (shape.base_ge_two _) hp hpdvd
  have hlambdaOne := (primeProportion_bounds (shape.base_ge_two fixed.reference.2.1) p).2
  have hrho := testRho_pos hs hlambda
  have halpha := (testAlpha_bounds hs hlambda hlambdaOne).1
  have hsep := baseSeparation_pos shape.base shape.base_ge_two fixed.reference.2.1 hindep
  obtain ⟨hbudget, hsquare⟩ := common_prime_gap_budget hs hlambda hlambdaOne hsep hepsomega
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventual_family_radix_bounds shape.base shape.base_ge_two fixed.reference.2.1 hepsilon]
    with N hN hradix
  let k := actualRadixExponents shape.base fixed.reference.2.1 N epsilon
  let M := bottomModuli shape.base k fixed.reference.2.1 shape.degree N
    (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
    (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta
  have hM : polynomialBottomModuli fixed epsilon N = M :=
    polynomialBottomModuli_eq fixed epsilon N _ _ beta hheight
  have hgap := rounded_modulus_prime_gaps shape.base k shape.base_ge_two
    (fun a => (hradix a).2.2.2) fixed.reference.2.1 shape.degree hp hN hrho.le halpha.le
    hbeta (fun a => (hradix a).2.1) hbudget hsquare
  have hMpos : 0 < M fixed.reference.2.1 :=
    bottomModuli_pos shape.base k shape.base_ge_two fixed.reference.2.1 shape.degree
      N _ _ beta fixed.reference.2.1
  have hdiv := (hp.pow_dvd_iff_le_factorization hMpos.ne').mpr hgap.2.1
  rw [hM, ← pow_mul, Nat.mul_comm]
  exact hdiv

/-- Paper: b:mb-commonmodulus, b:sp-avoid. Every actual grid
with the prescribed lower heights has the exact factorization `M₀ = D₀ R₀`,
positive natural `D₀`, square divisibility and the original size comparison.
The threshold precedes every grid and its inverse-multiplier choice. -/
theorem eventually_polynomialGrid_return_factorization {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {epsilon beta : ℝ} (hepsilon : 0 < epsilon)
    (hepsomega : epsilon ≤ testOmega shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p)
      (baseSeparation shape.base fixed.reference.2.1) ^ 4)
    (hbeta : (1 / 10 : ℝ) ≤ beta)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 shape.degree
      (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta a) :
    ∀ᶠ N : ℝ in atTop, ∀ grid : LocalGrid fixed epsilon N,
      (∀ a, grid.lowerHeight a = ceilingHeight (localBaseRadix fixed epsilon N a)
        N (fixed.heightScale a)) →
      let R := p ^ primeScaleHeight p N (testRho shape.degree
        (primeProportion (shape.base fixed.reference.2.1) p))
      let D := grid.commonModulus / R
      R ^ 2 ∣ bottomLCM (polynomialBottomModuli fixed epsilon N) ∧
        R ^ 2 ∣ grid.commonModulus ∧ 1 ≤ R ∧ 1 ≤ D ∧
        grid.commonModulus = D * R ∧ R ∣ D ∧ grid.commonModulus ∣ D ^ 2 ∧
        D ≤ grid.commonModulus := by
  filter_upwards [eventually_polynomial_return_square_dvd_bottom fixed hs hindep hp hpdvd
    hepsilon hepsomega hbeta hheight] with N hselected
  intro grid hlower
  dsimp only
  let R := p ^ primeScaleHeight p N (testRho shape.degree
    (primeProportion (shape.base fixed.reference.2.1) p))
  have hR : 0 < R := pow_pos hp.pos _
  have hbottom : polynomialBottomModuli fixed epsilon N fixed.reference.2.1 ∣
      grid.commonModulus := by
    simpa only [hlower, polynomialBottomModuli] using grid.lowerModulus_dvd fixed.reference.2.1
  have hsquare : R ^ 2 ∣ grid.commonModulus := hselected.trans hbottom
  have hRdvd : R ∣ grid.commonModulus :=
    (show R ∣ R ^ 2 from ⟨R, by ring⟩).trans hsquare
  have hD : 0 < grid.commonModulus / R :=
    Nat.div_pos (Nat.le_of_dvd (by have := grid.commonModulus_pos; omega) hRdvd) hR
  obtain ⟨hreturn, hstep⟩ := step_divisibilities hR hsquare
  exact ⟨hselected.trans (bottom_dvd_lcm _ _), hsquare, hR, hD,
    (Nat.div_mul_cancel hRdvd).symm, hreturn, hstep, Nat.div_le_self _ _⟩

end GelfondSarnak.Transfer
