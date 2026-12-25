module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.RationalScalarCount
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticScalarFamily
public import GelfondSarnak.Transfer.PolynomialRows.Multibase.StaticScalarBounds

@[expose] public section

/-! # The original Type-I monomial and selected scalar core -/

section MonomialScalars

/-! The original Type-I scalar is a single monomial. The actual multibase
scale bound places that monomial in the central half interval, uniformly
in every allowed multiplier and clearing factor. No pair exception is used. -/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- Paper: b:glob-coefficient-uniformity, b:mb-parameters.
The multibase leading-coefficient allowance fits in the Type-I scale reserve. -/
theorem typeI_multibase_leading_exponent_reserve {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) :
    testOmega degree lambda separation ^ 4 / 100 ≤ testAlpha degree lambda / 1000000 := by
  have halpha := (testAlpha_bounds hdegree hlambda hlambda1).1
  have homega := testOmega_bounds hdegree hlambda hlambda1 hsep
  have hsmall := multibaseOmega_degree_power_bound hdegree (by omega : 1 ≤ degree) hlambda hsep
  norm_num only [Nat.reduceSub, pow_zero, Nat.cast_one, one_mul] at hsmall
  have hfourth : testOmega degree lambda separation ^ 4 ≤ testOmega degree lambda separation := by
    calc
      _ = testOmega degree lambda separation ^ 3 * testOmega degree lambda separation := by ring
      _ ≤ 1 * testOmega degree lambda separation :=
        mul_le_mul_of_nonneg_right
          (pow_le_one₀ homega.1.le homega.2.2.2.2 (n := 3)) homega.1.le
      _ = _ := one_mul _
  linarith

/-- Paper: b:glob-coefficient-uniformity, b:mb-scalechecks.
The varying positive leading coefficient and the original Type-I multiplier
jointly satisfy the unchanged multibase scale hypothesis. -/
theorem typeI_leading_multiplier_scale_bound {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation N leading multiplier : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hN : 1 ≤ N) (hmultiplier : 0 ≤ multiplier)
    (hleading : leading ≤ N ^ (testOmega degree lambda separation ^ 4 / 100))
    (hscale : multiplier ^ degree ≤ N ^ (testAlpha degree lambda / 250000)) :
    leading * multiplier ^ degree ≤ N ^ (testAlpha degree lambda / 1000) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have halpha := (testAlpha_bounds hdegree hlambda hlambda1).1
  have hreserve := typeI_multibase_leading_exponent_reserve hdegree hlambda hlambda1 hsep
  calc
    _ ≤ N ^ (testOmega degree lambda separation ^ 4 / 100) *
        N ^ (testAlpha degree lambda / 250000) :=
      mul_le_mul hleading hscale (pow_nonneg hmultiplier _) (by positivity)
    _ = N ^ (testOmega degree lambda separation ^ 4 / 100 + testAlpha degree lambda / 250000) :=
      (Real.rpow_add hNpos _ _).symm
    _ ≤ N ^ (testAlpha degree lambda / 1000) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Paper: b:mb-scalechecks, b:mb-slopeleading, b:mb-slopedifference.
The original Type-I scalar is separated without an exceptional multiplier.
The hypothesis is the literal `leading * multiplier ^ degree` scale bound,
and the rational numerator, denominator and clearing factor retain their
original values. -/
theorem eventually_typeI_multibase_scalar_separation_uniform {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation leadingLower : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      ∀ (k : ℕ) (multiplier : ℝ) (numerator : ℤ) (R clearing : ℕ),
      k ≤ degree → 1 ≤ multiplier →
      leading * multiplier ^ degree ≤ N ^ (testAlpha degree lambda / 1000) →
      numerator ≠ 0 → 1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      1 ≤ clearing → (clearing : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 3) →
      |(numerator : ℝ) / R| ≤ 2 * N ^ (-(5 * testAlpha degree lambda / 2)) →
      N ^ (-2 : ℝ) ≤ circleNorm
        (((numerator : ℝ) / R * clearing * leading) * multiplier ^ k) := by
  let alpha := testAlpha degree lambda
  let omega := testOmega degree lambda separation
  have halpha : 0 < alpha := (testAlpha_bounds hdegree hlambda hlambda1).1
  have homega := testOmega_bounds hdegree hlambda hlambda1 hsep
  have hsmall := multibaseOmega_degree_power_bound hdegree (by omega : 1 ≤ degree) hlambda hsep
  norm_num only [Nat.reduceSub, pow_zero, Nat.cast_one, one_mul] at hsmall
  have hcube : omega ^ 3 ≤ omega := by
    have hsquare := pow_le_one₀ homega.1.le homega.2.2.2.2 (n := 2)
    change omega ≤ alpha / 10000000000 at hsmall
    have hpos : 0 < omega := homega.1
    nlinarith [mul_le_mul_of_nonneg_right hsquare hpos.le]
  have hexponent : -(5 * alpha / 2) + omega ^ 3 + alpha / 1000 < 0 := by
    change omega ≤ alpha / 10000000000 at hsmall
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_le 4 hexponent,
    eventually_multibase_rational_scalar_coefficient hdegree hlambda hlambda1 hsep hleadingLower]
    with N hN hhalf hcoefficient
  intro leading hleadingBound k multiplier numerator R clearing hk hm hscale hnum hR hRheight hb hbheight hnumheight
  have hleading : 0 < leading := hleadingLower.trans_le hleadingBound
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hmpos : 0 < multiplier := zero_lt_one.trans_le hm
  have hpower : leading * multiplier ^ k ≤ N ^ (alpha / 1000) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm hk) hleading.le).trans hscale
  have hupper : |((numerator : ℝ) / R * clearing * leading) * multiplier ^ k| ≤
      2 * N ^ (-(5 * alpha / 2) + omega ^ 3 + alpha / 1000) := by
    calc
      _ = |(numerator : ℝ) / R| * clearing * (leading * multiplier ^ k) := by
        rw [abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (show (0 : ℝ) ≤ clearing from Nat.cast_nonneg clearing),
          abs_of_pos hleading, abs_of_nonneg (pow_nonneg hmpos.le _)]
        ring
      _ ≤ (2 * N ^ (-(5 * alpha / 2))) * N ^ (omega ^ 3) * N ^ (alpha / 1000) :=
        mul_le_mul
          (mul_le_mul hnumheight hbheight (Nat.cast_nonneg clearing) (by positivity))
          hpower (by positivity) (by positivity)
      _ = 2 * (N ^ (-(5 * alpha / 2)) * N ^ (omega ^ 3) * N ^ (alpha / 1000)) := by ring
      _ = _ := by rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
  have hcentral : |((numerator : ℝ) / R * clearing * leading) * multiplier ^ k| ≤ 1 / 2 := by
    simp only [Real.rpow_zero] at hhalf
    linarith
  have hcoefficientLower0 := (hcoefficient numerator R clearing hnum hR hRheight hb hbheight hnumheight).1
  have hcoefficientMonotone : |(numerator : ℝ) / R * clearing * leadingLower| ≤
      |(numerator : ℝ) / R * clearing * leading| := by
    simpa only [abs_mul, abs_of_pos hleadingLower, abs_of_pos hleading] using
      mul_le_mul_of_nonneg_left hleadingBound (abs_nonneg ((numerator : ℝ) / R * clearing))
  have hcoefficientLower := hcoefficientLower0.trans hcoefficientMonotone
  rw [circleNorm_eq_abs_of_abs_le_half hcentral, abs_mul,
    abs_of_nonneg (pow_nonneg hmpos.le _)]
  calc
    _ ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ ≤ |(numerator : ℝ) / R * clearing * leading| := hcoefficientLower
    _ ≤ |(numerator : ℝ) / R * clearing * leading| * multiplier ^ k :=
      le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hm)

/-- Paper: b:mb-scalechecks, b:mb-slopeleading, b:mb-slopedifference.
The fixed-input form of the exception-free Type-I monomial separation is
a specialization of the version uniform in every larger leading coefficient. -/
theorem eventually_typeI_multibase_scalar_separation {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation leading : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) (hleading : 0 < leading) :
    ∀ᶠ N : ℝ in atTop, ∀ (k : ℕ) (multiplier : ℝ) (numerator : ℤ) (R clearing : ℕ),
      k ≤ degree → 1 ≤ multiplier →
      leading * multiplier ^ degree ≤ N ^ (testAlpha degree lambda / 1000) →
      numerator ≠ 0 → 1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      1 ≤ clearing → (clearing : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 3) →
      |(numerator : ℝ) / R| ≤ 2 * N ^ (-(5 * testAlpha degree lambda / 2)) →
      N ^ (-2 : ℝ) ≤ circleNorm
        (((numerator : ℝ) / R * clearing * leading) * multiplier ^ k) := by
  filter_upwards [eventually_typeI_multibase_scalar_separation_uniform
    hdegree hlambda hlambda1 hsep hleading] with N hscalar
  exact hscalar leading le_rfl

/-- Paper: b:mb-slopeleading, b:mb-slopedifference.
Every branch of the original Type-I scalar uses its sole multiplier. -/
theorem typeI_staticScalarSameGroup {Label : Type*} {H Q : ℕ}
    (modulus : Label → ℕ → ℝ) (target N rho : ℝ) (Delta : Label → ℕ → ℕ)
    (i : LowerTestIndex Label H Q) :
    staticScalarSameGroup (fun _ : Label => true) modulus target N rho Delta i = true := by
  unfold staticScalarSameGroup
  split_ifs <;> rfl

/-- Paper: b:mb-slopeleading, b:mb-slopedifference.
The selected original row scalar for one group is exactly one monomial.
Both rational contributions are added before testing its nonzero numerator;
the auxiliary clearing degree is independent of its actual monomial degree. -/
theorem RowRepresentation.selectedScalar_eq_typeIMonomial {κ Label : Type*} [Fintype κ]
    {H Q : ℕ} {rows : κ → ℝ[X]} {order : κ → ℕ} {active : Finset κ}
    (representation : RowRepresentation rows order active) (degree auxiliaryDegree : ℕ)
    (multiplier : Label → ℝ) (position : Label → ℤ) (reference : Label)
    (modulus : Label → ℕ → ℝ) (target N rho leading m : ℝ)
    (rowLabel : Label → κ) (differenceRow : κ) (R Deltastar : ℕ)
    (Delta : Label → ℕ → ℕ) (n : ℤ) (i : LowerTestIndex Label H Q) (z : ℤ)
    (hmultiplier : ∀ a, multiplier a = m)
    (hrows : ∀ a, (rows (rowLabel a)).eval (n : ℝ) = leading * m ^ degree)
    (hdifference : (rows differenceRow).eval (n : ℝ) = leading * m ^ (degree - 1)) :
    representation.originalRationalScalar auxiliaryDegree R
      (selectedScalarCoefficients degree multiplier position modulus reference target N rho
        rowLabel differenceRow R Deltastar Delta i z) n =
      ((referenceScalarNumerator
          (staticScalarSameGroup (fun _ : Label => true) modulus target N rho Delta i)
          (staticScalarLeft degree (fun _ : Label => true) position reference modulus target N rho
            R Deltastar Delta i z)
          (staticScalarRight degree (fun _ : Label => true) modulus target N rho Deltastar Delta i z) : ℝ) /
        R * (constraintDenominator auxiliaryDegree representation.denominator : ℝ) * leading) *
        m ^ staticScalarOrder degree (fun _ : Label => true) modulus target i := by
  have heq : lowerSlopeCancellation multiplier modulus reference target i ↔
      staticSlopeCancellation (fun _ : Label => true) modulus target i := by
    constructor
    · intro hc
      exact ⟨rfl, hc.2⟩
    · intro hc
      exact ⟨(hmultiplier _).trans (hmultiplier _).symm, hc.2⟩
  rw [typeI_staticScalarSameGroup]
  by_cases hc : staticSlopeCancellation (fun _ : Label => true) modulus target i
  · have hc' := heq.mpr hc
    simp only [selectedScalarCoefficients, if_pos hc', staticScalarLeft, staticScalarRight,
      staticScalarOrder, if_pos hc, referenceScalarNumerator, if_true, add_zero]
    rw [representation.originalRationalScalar_two, hdifference]
    simp only [Int.cast_zero, zero_div, zero_mul, add_zero]
    ring
  · have hc' := mt heq.mp hc
    simp only [selectedScalarCoefficients, if_neg hc', staticScalarLeft, staticScalarRight,
      staticScalarOrder, if_neg hc, referenceScalarNumerator, if_true]
    by_cases hsmall : (Delta i.label i.height : ℝ) ≤ N ^ (rho / 2)
    · simp only [if_pos hsmall]
      rw [representation.originalRationalScalar_two, hrows i.label, hrows reference]
      push_cast
      ring
    · simp only [if_neg hsmall]
      rw [representation.originalRationalScalar_two, hrows reference]
      simp only [Int.cast_zero, zero_div, zero_mul, add_zero]
      ring

end
end GelfondSarnak.Transfer.PolynomialRows

end MonomialScalars

section SelectedScalars

/-! The three actual selected Type-I scalar branches satisfy all scalar
tests simultaneously. The same row representation and original multiplier
are used throughout; there is no exceptional set of multipliers. -/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- Paper: b:glob-coefficient-uniformity, b:mb-slopeleading,
b:mb-slopedifference. All original selected scalar branches share a threshold
that depends only on a fixed positive lower bound for the leading coefficient. -/
theorem eventually_typeI_selected_scalar_separation_uniform {κ Label : Type*}
    [Fintype κ] [Fintype Label] {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation leadingLower : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (representation : RowRepresentation rows order active) (auxiliaryDegree H Q R Deltastar : ℕ),
      1 ≤ Q → (Q : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4) →
      1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      (constraintDenominator auxiliaryDegree representation.denominator : ℝ) ≤
        N ^ (testOmega degree lambda separation ^ 3) →
      ∀ (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
        (multiplier : Label → ℝ) (position : Label → ℤ) (reference : Label)
        (modulus : Label → ℕ → ℝ) (target rho m : ℝ)
        (rowLabel : Label → κ) (differenceRow : κ) (Delta : Label → ℕ → ℕ) (n : ℤ),
      1 ≤ m → leading * m ^ degree ≤ N ^ (testAlpha degree lambda / 1000) →
      (∀ a, multiplier a = m) →
      (∀ a, (rows (rowLabel a)).eval (n : ℝ) = leading * m ^ degree) →
      (rows differenceRow).eval (n : ℝ) = leading * m ^ (degree - 1) →
      |(Deltastar : ℝ) / R| ≤ N ^ (-(3 * testAlpha degree lambda)) →
      ∀ (i : lowerTestFamily H Q lowerHeight near) (z : ℤ), z ≠ 0 →
      |(z : ℝ)| ≤ N ^ (10 * testOmega degree lambda separation) →
      |((position i.val.label - position reference : ℤ) : ℝ)| ≤
        N ^ (testOmega degree lambda separation ^ 4) →
      ((Delta i.val.label i.val.height : ℝ) ≤ N ^ (rho / 2) →
        |(Delta i.val.label i.val.height : ℝ) / R| ≤ N ^ (-(3 * testAlpha degree lambda))) →
      (¬ (Delta i.val.label i.val.height : ℝ) ≤ N ^ (rho / 2) →
        |((R / Nat.gcd R (Delta i.val.label i.val.height) : ℕ) : ℝ) * Deltastar / R| ≤
          Q * N ^ (-(3 * testAlpha degree lambda))) →
      referenceScalarNumerator
        (staticScalarSameGroup (fun _ : Label => true) modulus target N rho Delta i.val)
        (staticScalarLeft degree (fun _ : Label => true) position reference modulus target N rho
          R Deltastar Delta i.val z)
        (staticScalarRight degree (fun _ : Label => true) modulus target N rho Deltastar Delta i.val z) ≠ 0 →
      N ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar auxiliaryDegree R
        (selectedScalarCoefficients degree multiplier position modulus reference target N rho
          rowLabel differenceRow R Deltastar Delta i.val z) n) := by
  filter_upwards [eventually_typeI_multibase_scalar_separation_uniform hdegree hlambda hlambda1 hsep hleadingLower,
    eventually_staticScalar_bounds hdegree hlambda hlambda1 hsep] with N hmonomial hbounds
  intro leading hleadingBound rows order active representation auxiliaryDegree H Q R Deltastar hQ hQheight hR hRheight
    hclearing lowerHeight near multiplier position reference modulus target rho m rowLabel differenceRow
    Delta n hm hmheight hmultiplier hrows hdifference hstar i z hz hzheight hposition hsmall hlarge hnonzero
  rw [representation.selectedScalar_eq_typeIMonomial degree auxiliaryDegree multiplier position reference
    modulus target N rho leading m rowLabel differenceRow R Deltastar Delta n i.val z
    hmultiplier hrows hdifference]
  have hsize := hbounds Label H Q R Deltastar hQ hQheight lowerHeight near
    (fun _ : Label => true) position reference modulus target rho Delta hstar i z hzheight
    hposition hsmall hlarge
  have hmass := (referenceScalarNumerator_mass
    (staticScalarSameGroup (fun _ : Label => true) modulus target N rho Delta i.val)
    (staticScalarLeft degree (fun _ : Label => true) position reference modulus target N rho
      R Deltastar Delta i.val z)
    (staticScalarRight degree (fun _ : Label => true) modulus target N rho Deltastar Delta i.val z) R).trans
      (show _ ≤ 2 * N ^ (-(5 * testAlpha degree lambda / 2)) by linarith [hsize.1, hsize.2])
  apply hmonomial leading hleadingBound _ m _ R (constraintDenominator auxiliaryDegree representation.denominator)
    (staticScalarOrder_bounds hdegree (fun _ : Label => true) modulus target i.val).2
    hm hmheight hnonzero hR hRheight _ hclearing hmass
  unfold constraintDenominator
  exact Nat.one_le_pow _ _ representation.denominator_pos

/-- Paper: b:mb-scalechecks, b:mb-slopeleading, b:mb-slopedifference, b:sp-scalar. All actual selected Type-I scalars are separated by the
original `N^(-2)` threshold. The only nonanalytic inputs are the literal
row identities, the residue geometry, and nonzero integer numerators.
The latter are discharged for the actual one-group grid separately. -/
theorem eventually_typeI_selected_scalar_separation {κ Label : Type*}
    [Fintype κ] [Fintype Label] {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation leading : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) (hleading : 0 < leading) :
    ∀ᶠ N : ℝ in atTop,
      ∀ (rows : κ → ℝ[X]) (order : κ → ℕ) (active : Finset κ)
        (representation : RowRepresentation rows order active) (auxiliaryDegree H Q R Deltastar : ℕ),
      1 ≤ Q → (Q : ℝ) ≤ N ^ (testOmega degree lambda separation ^ 4) →
      1 ≤ R → (R : ℝ) ≤ N ^ (19 / 25 : ℝ) →
      (constraintDenominator auxiliaryDegree representation.denominator : ℝ) ≤
        N ^ (testOmega degree lambda separation ^ 3) →
      ∀ (lowerHeight : Label → ℕ) (near : Label → ℕ → Prop)
        (multiplier : Label → ℝ) (position : Label → ℤ) (reference : Label)
        (modulus : Label → ℕ → ℝ) (target rho m : ℝ)
        (rowLabel : Label → κ) (differenceRow : κ) (Delta : Label → ℕ → ℕ) (n : ℤ),
      1 ≤ m → leading * m ^ degree ≤ N ^ (testAlpha degree lambda / 1000) →
      (∀ a, multiplier a = m) →
      (∀ a, (rows (rowLabel a)).eval (n : ℝ) = leading * m ^ degree) →
      (rows differenceRow).eval (n : ℝ) = leading * m ^ (degree - 1) →
      |(Deltastar : ℝ) / R| ≤ N ^ (-(3 * testAlpha degree lambda)) →
      ∀ (i : lowerTestFamily H Q lowerHeight near) (z : ℤ), z ≠ 0 →
      |(z : ℝ)| ≤ N ^ (10 * testOmega degree lambda separation) →
      |((position i.val.label - position reference : ℤ) : ℝ)| ≤
        N ^ (testOmega degree lambda separation ^ 4) →
      ((Delta i.val.label i.val.height : ℝ) ≤ N ^ (rho / 2) →
        |(Delta i.val.label i.val.height : ℝ) / R| ≤ N ^ (-(3 * testAlpha degree lambda))) →
      (¬ (Delta i.val.label i.val.height : ℝ) ≤ N ^ (rho / 2) →
        |((R / Nat.gcd R (Delta i.val.label i.val.height) : ℕ) : ℝ) * Deltastar / R| ≤
          Q * N ^ (-(3 * testAlpha degree lambda))) →
      referenceScalarNumerator
        (staticScalarSameGroup (fun _ : Label => true) modulus target N rho Delta i.val)
        (staticScalarLeft degree (fun _ : Label => true) position reference modulus target N rho
          R Deltastar Delta i.val z)
        (staticScalarRight degree (fun _ : Label => true) modulus target N rho Deltastar Delta i.val z) ≠ 0 →
      N ^ (-2 : ℝ) ≤ circleNorm (representation.originalRationalScalar auxiliaryDegree R
        (selectedScalarCoefficients degree multiplier position modulus reference target N rho
          rowLabel differenceRow R Deltastar Delta i.val z) n) := by
  filter_upwards [eventually_typeI_selected_scalar_separation_uniform
    (κ := κ) (Label := Label) hdegree hlambda hlambda1 hsep hleading] with N hscalar
  exact hscalar leading le_rfl

end
end GelfondSarnak.Transfer.PolynomialRows

end SelectedScalars
