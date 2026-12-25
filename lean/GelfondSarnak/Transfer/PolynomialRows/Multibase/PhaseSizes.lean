module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ActualAvoidance
public import GelfondSarnak.Transfer.PolynomialRows.Avoidance.PhaseCoefficientBounds

@[expose] public section

/-! The genuine multibase frequency factors fit the exact rational and
integral numerator bounds. All scale-dependent frequencies remain uniform. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Polynomial Filter Parameters TestGeometry

/-- The entire original signed-frequency and position budget is much
smaller than half of the actual multibase rational decay margin. -/
theorem multibase_phase_exponent_margin {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) :
    10 * testOmega degree lambda separation + 31 * testOmega degree lambda separation ^ 4 <
      testAlpha degree lambda / 2 := by
  have ho := testOmega_bounds hdegree hlambda hlambda1 hsep
  have ht := multibaseOmega_degree_power_bound hdegree (by omega : 1 ≤ degree) hlambda hsep
  norm_num only [Nat.reduceSub, pow_zero, Nat.cast_one, one_mul] at ht
  have ha := (testAlpha_bounds hdegree hlambda hlambda1).1
  have hfour : testOmega degree lambda separation ^ 4 ≤ testOmega degree lambda separation := by
    have hcube := pow_le_one₀ ho.1.le ho.2.2.2.2 (n := 3)
    nlinarith [mul_le_mul_of_nonneg_right hcube ho.1.le]
  linarith

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. Every actual
rational phase numerator of the form `c z k residue` has size at most
`N^(-5 alpha/2)` once the genuine residue factor has its geometric bound.
The one extra `omega^4` reserve includes the gcd case and a position
difference; the constant is fixed before the scale threshold. -/
theorem eventually_multibase_rational_phase_size {degree : ℕ} (hdegree : 2 ≤ degree)
    {lambda separation : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1)
    (hsep : 0 < separation) (constant : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ z k residue : ℝ,
      |z| ≤ N ^ (10 * testOmega degree lambda separation) →
      |k| ≤ N ^ (30 * testOmega degree lambda separation ^ 4) →
      |residue| ≤ N ^ (testOmega degree lambda separation ^ 4 - 3 * testAlpha degree lambda) →
      |constant * z * k * residue| ≤ N ^ (-(5 * testAlpha degree lambda / 2)) := by
  have hm := multibase_phase_exponent_margin hdegree hlambda hlambda1 hsep
  have h := eventually_three_factor_quotient (constant := constant)
    (aPower := 10 * testOmega degree lambda separation)
    (bPower := 30 * testOmega degree lambda separation ^ 4)
    (cPower := testOmega degree lambda separation ^ 4 - 3 * testAlpha degree lambda)
    (denominatorPower := 0) (decay := 5 * testAlpha degree lambda / 2)
    (by linarith)
  filter_upwards [h] with N hN
  intro z k residue hz hk hresidue
  simpa only [Real.rpow_zero, div_one] using hN z k residue 1 hz hk hresidue (by simp)

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. The sparse pair
of actual integer numerators has the exact rational coefficient mass
used by the original reconstruction argument, even when labels coincide. -/
theorem twoRowCoefficients_multibase_mass {κ : Type*} [Fintype κ]
    (first second : κ) (a b : ℤ) (R : ℕ) {N alpha : ℝ}
    (ha : |(a : ℝ) / R| ≤ N ^ (-(5 * alpha / 2)))
    (hb : |(b : ℝ) / R| ≤ N ^ (-(5 * alpha / 2))) :
    (∑ i, |(twoRowCoefficients first second a b i : ℝ) / R|) ≤
      2 * N ^ (-(5 * alpha / 2)) := by
  exact (twoRowCoefficients_mass first second a b R).trans (by linarith)

/-- The actual integral coefficient budget has a strict reserve after
all signed test frequencies and the single position factor are counted. -/
theorem multibase_integer_exponent_margin {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    10 * testOmega degree lambda separation + 31 * testOmega degree lambda separation ^ 4 +
      modulusConstant baseCount degree + 3 < 2 * modulusConstant baseCount degree := by
  have hm := multibase_phase_exponent_margin hdegree hlambda hlambda1 hsep
  have ha := (testAlpha_bounds hdegree hlambda hlambda1).2
  have hr := testRho_small hdegree hlambda hlambda1
  have hp := degreeConstant_pos hdegree
  have ht : (0 : ℝ) ≤ baseCount := Nat.cast_nonneg _
  have hC : 20 ≤ modulusConstant baseCount degree := by unfold modulusConstant; nlinarith
  linarith

/-- Paper: b:mb-slopeleading, b:mb-slopedifference. Each actual
integral numerator fits half of `N^(2 C1)`, allowing the unchanged two-row
coefficients to be bounded without assuming that their labels differ. -/
theorem eventually_multibase_integer_phase_size {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (constant : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ z k integral : ℝ,
      |z| ≤ N ^ (10 * testOmega degree lambda separation) →
      |k| ≤ N ^ (30 * testOmega degree lambda separation ^ 4) →
      |integral| ≤ N ^ (modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4) →
      2 * |constant * z * k * integral| ≤ N ^ (2 * modulusConstant baseCount degree) := by
  have hm := multibase_integer_exponent_margin hdegree baseCount hlambda hlambda1 hsep
  have h := eventually_three_factor_quotient (constant := 2 * constant)
    (aPower := 10 * testOmega degree lambda separation)
    (bPower := 30 * testOmega degree lambda separation ^ 4)
    (cPower := modulusConstant baseCount degree + 3 + testOmega degree lambda separation ^ 4)
    (denominatorPower := 0) (decay := -(2 * modulusConstant baseCount degree))
    (by linarith)
  filter_upwards [h] with N hN
  intro z k integral hz hk hi
  have hh := hN z k integral 1 hz hk hi (by simp)
  rw [div_one, neg_neg] at hh
  rw [show 2 * constant * z * k * integral = 2 * (constant * z * k * integral) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  exact hh

/-- Sparse integral original-row coefficients retain their actual two
contributions inside the exact `N^(2 C1)` height budget. -/
theorem twoRowCoefficients_multibase_height {κ : Type*} (first second : κ)
    (a b : ℤ) {N C1 : ℝ}
    (ha : 2 * |(a : ℝ)| ≤ N ^ (2 * C1))
    (hb : 2 * |(b : ℝ)| ≤ N ^ (2 * C1)) (i : κ) :
    |(twoRowCoefficients first second a b i : ℝ)| ≤ N ^ (2 * C1) := by
  exact (twoRowCoefficients_height first second a b i).trans (by linarith)

end
end GelfondSarnak.Transfer.PolynomialRows
