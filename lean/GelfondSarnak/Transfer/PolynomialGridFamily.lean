module

public import GelfondSarnak.Transfer.PolynomialGridReturn

@[expose] public section

/-!
# Actual polynomial grids chosen before the original multiplier pairs

The witness contains only the original rounded grid and its arithmetic
properties. Its existence is proved from the original grid construction
and the prime-gap return factorization. A finite stage family has one
threshold, after which all its grids are chosen together. Neither the
witness nor its choice has a polynomial, position, or multiplier argument.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Filter Targets TestGeometry Parameters

/-- The literal original prime-power return modulus at the grid scale. -/
abbrev polynomialGridReturnModulus {shape : LocalShape}
    (fixed : LocalFixed shape) (p : ℕ) (N : ℝ) : ℕ :=
  p ^ primeScaleHeight p N (testRho shape.degree
    (primeProportion (shape.base fixed.reference.2.1) p))

/-- The actual grid and common multiplier, with the original arithmetic
fields consumed by both Type-I and Type-II local-hypothesis theorems.
All quotient fields concern natural division by the displayed return
modulus. No polynomial test or analytic estimate is a witness field. -/
structure PolynomialGridWitness {shape : LocalShape} (fixed : LocalFixed shape)
    (p : ℕ) (beta N : ℝ) where
  grid : LocalGrid fixed (localEpsilon fixed) N
  commonMultiplier : ℕ
  commonMultiplier_pos : 1 ≤ commonMultiplier
  commonMultiplier_le : commonMultiplier ≤ polynomialGridReturnModulus fixed p N
  lowerHeight_eq : ∀ a, grid.lowerHeight a =
    ceilingHeight (localBaseRadix fixed (localEpsilon fixed) N a) N (fixed.heightScale a)
  retainedHeight_eq : grid.retainedHeight =
    selectedHeight (localRadix fixed (localEpsilon fixed) N) N
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta
  commonModulus_eq : grid.commonModulus =
    commonMultiplier * bottomLCM (polynomialBottomModuli fixed (localEpsilon fixed) N)
  targetModulus_eq : grid.targetModulus =
    selectedTargetModulus (shape.base fixed.reference.2.1)
      (actualRadixExponents shape.base fixed.reference.2.1 N
        (localEpsilon fixed) fixed.reference.2.1) N
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta
  inverse_congruence : Nat.ModEq (polynomialGridReturnModulus fixed p N)
    (commonMultiplier * (bottomLCM (polynomialBottomModuli fixed (localEpsilon fixed) N) /
      polynomialBottomModuli fixed (localEpsilon fixed) N fixed.reference.2.1)) 1
  foreign_divisibility : ∀ a, a ≠ fixed.reference.2.1 →
    polynomialBottomModuli fixed (localEpsilon fixed) N a ∣
      grid.commonModulus / polynomialGridReturnModulus fixed p N
  commonModulus_le : (grid.commonModulus : ℝ) ≤
    N ^ modulusConstant shape.baseCount shape.degree
  returnModulus_le : (polynomialGridReturnModulus fixed p N : ℝ) ≤ N ^ (19 / 25 : ℝ)
  return_square_dvd_bottomLCM : polynomialGridReturnModulus fixed p N ^ 2 ∣
    bottomLCM (polynomialBottomModuli fixed (localEpsilon fixed) N)
  return_square_dvd_common : polynomialGridReturnModulus fixed p N ^ 2 ∣ grid.commonModulus
  returnModulus_pos : 1 ≤ polynomialGridReturnModulus fixed p N
  quotient_pos : 1 ≤ grid.commonModulus / polynomialGridReturnModulus fixed p N
  commonModulus_factorization : grid.commonModulus =
    (grid.commonModulus / polynomialGridReturnModulus fixed p N) *
      polynomialGridReturnModulus fixed p N
  return_dvd_quotient : polynomialGridReturnModulus fixed p N ∣
    grid.commonModulus / polynomialGridReturnModulus fixed p N
  common_dvd_quotient_sq : grid.commonModulus ∣
    (grid.commonModulus / polynomialGridReturnModulus fixed p N) ^ 2
  quotient_le_common : grid.commonModulus / polynomialGridReturnModulus fixed p N ≤
    grid.commonModulus

/-- Paper: b:mb-commonmodulus, b:mb-parameters, b:sp-avoid.
The actual geometric witness exists at every sufficiently large scale.
Its lower heights, target, inverse, foreign divisibilities and exact
return factorization are proved by the original construction, rather
than supplied as hypotheses of this existence theorem. -/
theorem eventually_nonempty_polynomialGridWitness {shape : LocalShape}
    (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (shape.base a) (shape.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ shape.base fixed.reference.2.1)
    {beta : ℝ} (heps : localEpsilon fixed ≤ 1 / 1000)
    (hepsomega : localEpsilon fixed ≤ testOmega shape.degree
      (primeProportion (shape.base fixed.reference.2.1) p)
      (baseSeparation shape.base fixed.reference.2.1) ^ 4)
    (hbeta : (1 / 10 : ℝ) ≤ beta) (hbetaUpper : beta ≤ degreeConstant shape.degree)
    (hheight : ∀ a, fixed.heightScale a = bottomExponent fixed.reference.2.1 shape.degree
      (testRho shape.degree (primeProportion (shape.base fixed.reference.2.1) p))
      (testAlpha shape.degree (primeProportion (shape.base fixed.reference.2.1) p)) beta a) :
    ∀ᶠ N : ℝ in atTop, Nonempty (PolynomialGridWitness fixed p beta N) := by
  filter_upwards [eventually_exists_polynomialGrid fixed hs hindep hp hpdvd
      (localEpsilon_pos fixed) heps hepsomega hbeta hbetaUpper hheight,
    eventually_polynomialGrid_return_factorization fixed hs hindep hp hpdvd
      (localEpsilon_pos fixed) hepsomega hbeta hheight] with N hgrid hreturn
  dsimp only at hgrid
  obtain ⟨inverse, grid, hinverse, hinverseBound, hlower, hretained, hcommon,
    htarget, hcongruence, _hreturnOld, _hsquareOld, hforeign, hcommonBound, hreturnBound⟩ := hgrid
  obtain ⟨hsquareBottom, hsquareCommon, hreturnPositive, hquotientPositive,
    hfactorization, hreturnDivides, hcommonDivides, hquotientBound⟩ := hreturn grid hlower
  exact ⟨{
    grid := grid
    commonMultiplier := inverse
    commonMultiplier_pos := hinverse
    commonMultiplier_le := hinverseBound
    lowerHeight_eq := hlower
    retainedHeight_eq := hretained
    commonModulus_eq := hcommon
    targetModulus_eq := htarget
    inverse_congruence := hcongruence
    foreign_divisibility := hforeign
    commonModulus_le := hcommonBound
    returnModulus_le := hreturnBound
    return_square_dvd_bottomLCM := hsquareBottom
    return_square_dvd_common := hsquareCommon
    returnModulus_pos := hreturnPositive
    quotient_pos := hquotientPositive
    commonModulus_factorization := hfactorization
    return_dvd_quotient := hreturnDivides
    common_dvd_quotient_sq := hcommonDivides
    quotient_le_common := hquotientBound }⟩

/-- All actual stage grids at their own scales, chosen as one family.
The index may include the group case and the selected original reference,
as well as the stopping stage. -/
abbrev PolynomialGridFamily {ι : Type*} {shape : ι → LocalShape}
    (fixed : ∀ stage, LocalFixed (shape stage)) (prime : ι → ℕ)
    (beta zeta : ι → ℝ) (Y : ℝ) :=
  ∀ stage, PolynomialGridWitness (fixed stage) (prime stage) (beta stage) (Y ^ zeta stage)

/-- Paper: b:mb-parameters, b:sp-rows, b:sp-trans, b:sp-II.
A finite family of actual stopping-stage grids has one common original
scale threshold. Every grid is selected before any original polynomial,
position, multiplier pair or row representation. Local shapes and fixed
data may vary with the stage. -/
theorem eventually_nonempty_polynomialGridFamily {ι : Type*} [Fintype ι]
    {shape : ι → LocalShape} (fixed : ∀ stage, LocalFixed (shape stage))
    (prime : ι → ℕ) (beta zeta : ι → ℝ)
    (hs : ∀ stage, 2 ≤ (shape stage).degree)
    (hindep : ∀ stage a, a ≠ (fixed stage).reference.2.1 →
      ¬ MultiplicativelyDependent ((shape stage).base a)
        ((shape stage).base (fixed stage).reference.2.1))
    (hprime : ∀ stage, (prime stage).Prime)
    (hprimeDvd : ∀ stage, prime stage ∣ (shape stage).base (fixed stage).reference.2.1)
    (heps : ∀ stage, localEpsilon (fixed stage) ≤ 1 / 1000)
    (hepsomega : ∀ stage, localEpsilon (fixed stage) ≤
      testOmega (shape stage).degree
        (primeProportion ((shape stage).base (fixed stage).reference.2.1) (prime stage))
        (baseSeparation (shape stage).base (fixed stage).reference.2.1) ^ 4)
    (hbeta : ∀ stage, (1 / 10 : ℝ) ≤ beta stage)
    (hbetaUpper : ∀ stage, beta stage ≤ degreeConstant (shape stage).degree)
    (hheight : ∀ stage a, (fixed stage).heightScale a =
      bottomExponent (fixed stage).reference.2.1 (shape stage).degree
        (testRho (shape stage).degree
          (primeProportion ((shape stage).base (fixed stage).reference.2.1) (prime stage)))
        (testAlpha (shape stage).degree
          (primeProportion ((shape stage).base (fixed stage).reference.2.1) (prime stage)))
        (beta stage) a)
    (hzeta : ∀ stage, 0 < zeta stage) :
    ∀ᶠ Y : ℝ in atTop, Nonempty (PolynomialGridFamily fixed prime beta zeta Y) := by
  have hstage (stage : ι) : ∀ᶠ Y : ℝ in atTop,
      Nonempty (PolynomialGridWitness (fixed stage) (prime stage) (beta stage)
        (Y ^ zeta stage)) :=
    (tendsto_rpow_atTop (hzeta stage)).eventually
      (eventually_nonempty_polynomialGridWitness (fixed stage) (hs stage)
        (hindep stage) (hprime stage) (hprimeDvd stage) (heps stage) (hepsomega stage)
        (hbeta stage) (hbetaUpper stage) (hheight stage))
  filter_upwards [eventually_all.mpr hstage] with Y hall
  exact ⟨fun stage => Classical.choice (hall stage)⟩

/-- Paper: b:mb-parameters, b:sp-rows, b:sp-trans, b:sp-II.
The common threshold can be fixed before an entire choice function for
all stage grids at every later scale. The choices have no original-input
or multiplier argument. -/
theorem exists_polynomialGridFamily_threshold {ι : Type*} [Fintype ι]
    {shape : ι → LocalShape} (fixed : ∀ stage, LocalFixed (shape stage))
    (prime : ι → ℕ) (beta zeta : ι → ℝ)
    (hs : ∀ stage, 2 ≤ (shape stage).degree)
    (hindep : ∀ stage a, a ≠ (fixed stage).reference.2.1 →
      ¬ MultiplicativelyDependent ((shape stage).base a)
        ((shape stage).base (fixed stage).reference.2.1))
    (hprime : ∀ stage, (prime stage).Prime)
    (hprimeDvd : ∀ stage, prime stage ∣ (shape stage).base (fixed stage).reference.2.1)
    (heps : ∀ stage, localEpsilon (fixed stage) ≤ 1 / 1000)
    (hepsomega : ∀ stage, localEpsilon (fixed stage) ≤
      testOmega (shape stage).degree
        (primeProportion ((shape stage).base (fixed stage).reference.2.1) (prime stage))
        (baseSeparation (shape stage).base (fixed stage).reference.2.1) ^ 4)
    (hbeta : ∀ stage, (1 / 10 : ℝ) ≤ beta stage)
    (hbetaUpper : ∀ stage, beta stage ≤ degreeConstant (shape stage).degree)
    (hheight : ∀ stage a, (fixed stage).heightScale a =
      bottomExponent (fixed stage).reference.2.1 (shape stage).degree
        (testRho (shape stage).degree
          (primeProportion ((shape stage).base (fixed stage).reference.2.1) (prime stage)))
        (testAlpha (shape stage).degree
          (primeProportion ((shape stage).base (fixed stage).reference.2.1) (prime stage)))
        (beta stage) a)
    (hzeta : ∀ stage, 0 < zeta stage) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      Nonempty (∀ Y : ℝ, Y₀ ≤ Y → PolynomialGridFamily fixed prime beta zeta Y) := by
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp
    (eventually_nonempty_polynomialGridFamily fixed prime beta zeta hs hindep hprime hprimeDvd
      heps hepsomega hbeta hbetaUpper hheight hzeta)
  refine ⟨max 1 Y₁, le_max_left _ _, ?_⟩
  exact ⟨fun Y hY => Classical.choice (hY₁ Y ((le_max_right _ _).trans hY))⟩

end GelfondSarnak.Transfer
