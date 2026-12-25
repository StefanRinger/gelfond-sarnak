module

public import GelfondSarnak.Transfer.PolynomialRows.Connection.ScalarCounting
public import GelfondSarnak.Geometry.UpperExceptional

@[expose] public section

section OriginalPairExceptionsScope

/-! # One original Type-II event for the upper tests, scalar tests and diagonal

All thresholds precede the multiplier length and its finite probability
space. This is necessary because the original dyadic length varies with
the outer scale. No law is conditioned on successful tests.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry Targets

/-- Paper: b:mb-upper. The original upper-test threshold is uniform
in the subsequently chosen dyadic multiplier length and first law. -/
theorem eventually_typeII_original_upper_bad_bound (data : GlobalData) (degree : ℕ)
    (hdegree : 1 ≤ degree) (hs : 2 ≤ degree)
    (fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl)))
    (hindep : ∀ a, a ≠ fixed.reference.2.1 →
      ¬ MultiplicativelyDependent (data.bases.base a) (data.bases.base fixed.reference.2.1))
    {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ data.bases.base fixed.reference.2.1)
    {epsilon leading : ℝ} (hepsilon : 0 < epsilon) (hepsSmall : epsilon ≤ 1 / 1000)
    (heps : epsilon ≤ testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1) ^ 4)
    (hleading : 0 < leading) :
    ∀ᶠ N : ℝ in atTop, ∀ (M : ℕ) (hM : 0 < M),
      N ^ (5000 * modulusConstant data.bases.count degree) ≤ (M : ℝ) →
      ∀ outer : FiniteLaw (Fin M),
        letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        (outer.prod (FiniteLaw.uniform (Fin M))).real
          (fun pair => if upperFailure
            (paperUpperSystem data.bases.base
              (actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon)
              fixed.reference.2.1 degree p N leading)
            (retainedHeightCap epsilon fixed.windowLength)
            (N ^ testNu degree (primeProportion (data.bases.base fixed.reference.2.1) p)
              (baseSeparation data.bases.base fixed.reference.2.1))
            (N ^ (-(1 / 2 : ℝ))) ((M + pair.1.val : ℕ) : ℝ)
            ((M + pair.2.val : ℕ) : ℝ) then 1 else 0) ≤
          126 * (data.bases.count : ℝ) * (retainedHeightCap epsilon fixed.windowLength + 1 : ℕ) *
            N ^ (-3 * testNu degree (primeProportion (data.bases.base fixed.reference.2.1) p)
              (baseSeparation data.bases.base fixed.reference.2.1)) := by
  have hlambda := primeProportion_pos (data.bases.base_ge_two fixed.reference.2.1) hp hpdvd
  have hlambda1 := (primeProportion_bounds (data.bases.base_ge_two fixed.reference.2.1) p).2
  have hsep := baseSeparation_pos data.bases.base data.bases.base_ge_two fixed.reference.2.1 hindep
  have homega := (testOmega_bounds hs hlambda hlambda1 hsep).1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventual_family_radix_bounds data.bases.base data.bases.base_ge_two fixed.reference.2.1 hepsilon,
    eventually_constant_le_rpow (pow_pos homega 4) leading,
    eventual_typeII_single_failure data.bases.base data.bases.base_ge_two fixed.reference.2.1
      hindep hs hp hpdvd hleading] with N hN hgrid hleadingSize hsingle
  intro M hM hlength outer
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hlength' : N ^ (5000 * modulusConstant (Fintype.card (Fin data.bases.count)) degree) ≤ (M : ℝ) := by
    simpa only [Fintype.card_fin] using hlength
  have result := upper_failure_mass_bound
    (paperUpperSystem data.bases.base
      (actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon)
      fixed.reference.2.1 degree p N leading)
    outer (fun i : Fin M => ((M + i.val : ℕ) : ℝ))
    (retainedHeightCap epsilon fixed.windowLength) hN (testNu_bounds hs hlambda hsep).1.le
    (M : ℤ) hM
    (by
      intro referenceGroup a h k l first hheight hlower hl hkBound hlBound
      exact hsingle (actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon) epsilon
        (fun a => (hgrid a).2.2.2) hepsSmall heps (fun a => (hgrid a).2.1) hleadingSize
        a h k l referenceGroup first (M : ℤ) M hlower hl hkBound hlBound hlength')
  simpa only [Fintype.card_fin, Int.cast_add, Int.cast_natCast, Nat.cast_add] using result

/-- Paper: b:mb-parameters, b:sp-scalar. The original upper-test
power is stronger than the original scalar-event power. -/
theorem thirty_testOmega_le_three_testNu {degree : ℕ} (hs : 2 ≤ degree)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hsep : 0 < separation) :
    30 * testOmega degree lambda separation ≤ 3 * testNu degree lambda separation := by
  have hnu := (testNu_bounds hs hlambda hsep).1
  have hsreal : (2 : ℝ) ≤ degree := by exact_mod_cast hs
  have hsquareDegree : (4 : ℝ) ≤ (degree : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((degree : ℝ) - 2)]
  have hfour : (1 : ℝ) ≤ 4 ^ degree := one_le_pow₀ (by norm_num)
  have hproduct := mul_le_mul_of_nonneg_left hfour
    (show (0 : ℝ) ≤ (10 : ℝ) ^ 8 * (degree : ℝ) ^ 2 by positivity)
  have hden : 10 ≤ (10 : ℝ) ^ 8 * (degree : ℝ) ^ 2 * 4 ^ degree := by nlinarith
  have hsmall : testOmega degree lambda separation ≤ testNu degree lambda separation / 10 :=
    div_le_div_of_nonneg_left hnu.le (by norm_num) hden
  linarith

/-- The literal original joint failure event contains precisely the
multiplier diagonal, the previously counted scalar event, and the
previously counted upper-root event. -/
def typeIIPairBad (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    (positions : GlobalPosition data)
    {fixed : LocalFixed (globalLocalShape data degree 2 hdegree (Or.inr rfl))}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) (p : ℕ)
    (leading : ℝ) (first second : ℕ) : Prop :=
  first = second ∨
  typeIIScalarBad data degree hdegree positions grid (retainedHeightCap epsilon fixed.windowLength)
    (p ^ primeScaleHeight p N (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p)))
    (testOmega degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (testRho degree (primeProportion (data.bases.base fixed.reference.2.1) p))
    leading (first : ℝ) (second : ℝ) ∨
  upperFailure
    (paperUpperSystem data.bases.base
      (actualRadixExponents data.bases.base fixed.reference.2.1 N epsilon)
      fixed.reference.2.1 degree p N leading)
    (retainedHeightCap epsilon fixed.windowLength)
    (N ^ testNu degree (primeProportion (data.bases.base fixed.reference.2.1) p)
      (baseSeparation data.bases.base fixed.reference.2.1))
    (N ^ (-(1 / 2 : ℝ))) (first : ℝ) (second : ℝ)

/-- The fixed constant pays each original exceptional population exactly once. -/
def typeIIPairBadConstant (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    (epsilon length : ℝ) : ℝ :=
  252 * (Fintype.card (TypeIILabel data degree hdegree) : ℝ) * retainedHeightCap epsilon length + 1 +
    126 * (data.bases.count : ℝ) * (retainedHeightCap epsilon length + 1 : ℕ)

/-- The original joint exceptional constant is positive. -/
theorem typeIIPairBadConstant_pos (data : GlobalData) (degree : ℕ) (hdegree : 1 ≤ degree)
    (epsilon length : ℝ) : 0 < typeIIPairBadConstant data degree hdegree epsilon length := by
  unfold typeIIPairBadConstant
  positivity

end
end GelfondSarnak.Transfer.PolynomialRows.Connection

end OriginalPairExceptionsScope
