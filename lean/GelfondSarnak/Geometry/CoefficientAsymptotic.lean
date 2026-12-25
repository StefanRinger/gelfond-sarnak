module

public import GelfondSarnak.Geometry.CoefficientBounds
public import GelfondSarnak.Geometry.UpperParameters

@[expose] public section

/-! # Exact parameter instantiation of the upper mixed coefficient bounds -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open Filter

/-- Paper: b:mb-parameters, b:mb-upper. The fourth-power grid restriction lies below the test
frequency exponent. -/
theorem testOmega_four_le_testNu {s : ℕ} (hs : 2 ≤ s) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    testOmega s lambda separation ^ 4 ≤ testNu s lambda separation := by
  obtain ⟨homega0, homeganu, hnua, homegarho, homega1⟩ :=
    testOmega_bounds hs hlambda hlambda1 hsep
  have hsq : testOmega s lambda separation ^ 2 ≤ testOmega s lambda separation := by nlinarith
  have hfour : testOmega s lambda separation ^ 4 ≤ testOmega s lambda separation := by
    nlinarith [mul_self_le_mul_self (sq_nonneg (testOmega s lambda separation)) hsq]
  exact hfour.trans homeganu

/-- Paper: b:mb-upper. Both strict coefficient exponent margins follow from the fixed parameter
formulas. -/
theorem coefficient_exponent_margins {s : ℕ} (hs : 2 ≤ s) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    let rho := testRho s lambda
    let alpha := testAlpha s lambda
    let nu := testNu s lambda separation;
    -(1 / 2 : ℝ) < (s : ℝ) * rho - nu - 2 * (101 / 1000) ∧
      alpha / 1000 + (s : ℝ) * rho + nu - 2 * (s : ℝ) * rho < 0 ∧
      0 < (s : ℝ) * rho - 3 * nu ∧
      2 * nu - (s : ℝ) * rho < -((s : ℝ) * rho / 2) := by
  dsimp only
  have hrho := testRho_pos hs hlambda
  have hrhosmall := testRho_small hs hlambda hlambda1
  obtain ⟨ha0, ha⟩ := testAlpha_bounds hs hlambda hlambda1
  obtain ⟨hn0, hna, hns, hnr⟩ := testNu_bounds hs hlambda hsep
  have hsreal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hupper := typeI_upper_exponent_budget hs hlambda hlambda1 hsep
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Paper: b:mb-upper. The Type-I root test holds uniformly in all its varying moduli and multiplier
coefficients. -/
theorem eventual_typeI_scaled_root_test {s : ℕ} (hs : 2 ≤ s) {lambda separation p A : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hp : 0 < p) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ (P T R : ℕ) (coefficient : ℝ) (k l : ℤ),
      0 < P → 0 < T → A ≤ coefficient → coefficient ≤ N ^ (testAlpha s lambda / 1000) →
      N ^ testRho s lambda / p ≤ (R : ℝ) → (R : ℝ) ≤ N ^ testRho s lambda →
      (T : ℝ) ≤ N ^ (101 / 1000 : ℝ) →
      N ^ (2 * (s : ℝ) * testRho s lambda) ≤ P →
      N ^ (2 * (s : ℝ) * testRho s lambda) ≤ T →
      l ≠ 0 → |(k : ℝ)| ≤ N ^ testNu s lambda separation →
      |(l : ℝ)| ≤ N ^ testNu s lambda separation →
      k * (T : ℤ) + l * (P : ℤ) ≠ 0 →
      N ^ (-(1 / 2 : ℝ)) ≤ circleNorm
        (coefficient * (R : ℝ) ^ s * ((k : ℝ) / P + (l : ℝ) / T)) := by
  obtain ⟨hlowerMargin, hupperMargin, htypeIIlower, htypeIIupper⟩ :=
    coefficient_exponent_margins hs hlambda hlambda1 hsep
  have hconst : 0 < A / (2 * p ^ s) := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_rpow_le_const_mul_rpow hconst hlowerMargin,
    Parameters.eventually_const_mul_rpow_le 4 hupperMargin]
      with N hN hlow hhigh
  intro P T R coefficient k l hP hT hcoefficientLow hcoefficientHigh hRlow hRhigh
    hThigh hPlow hTlow hl hkB hlB hne
  obtain ⟨hlo, hup⟩ := scaled_mixed_rpow_bounds hP hT s hN hp hA
    (testNu_bounds hs hlambda hsep).1.le hcoefficientLow hcoefficientHigh hRlow hRhigh
    hThigh hPlow hTlow hl hkB hlB hne
  have hsmall : |coefficient * (R : ℝ) ^ s * ((k : ℝ) / P + (l : ℝ) / T)| ≤ 1 / 2 := by
    rw [Real.rpow_zero] at hhigh
    nlinarith only [hup, hhigh]
  rw [circleNorm_eq_abs_of_abs_le_half hsmall]
  exact hlow.trans hlo

/-- Paper: b:mb-moderatecoefficient. The actual mixed Type-II coefficient has the prescribed
two-sided range, uniformly in the mixed frequencies and moduli. -/
theorem eventual_typeII_scaled_coefficients {s : ℕ} (hs : 2 ≤ s) {lambda separation p A : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hp : 0 < p) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ (P T R : ℕ) (k l : ℤ),
      0 < P → 0 < T → A ≤ N ^ (testOmega s lambda separation ^ 4) →
      N ^ testRho s lambda / p ≤ (R : ℝ) → (R : ℝ) ≤ N ^ testRho s lambda →
      (T : ℝ) ≤ N ^ (degreeConstant s + testNu s lambda separation) →
      N ^ (2 * (s : ℝ) * testRho s lambda) ≤ P →
      N ^ (2 * (s : ℝ) * testRho s lambda) ≤ T →
      l ≠ 0 → |(k : ℝ)| ≤ N ^ testNu s lambda separation →
      |(l : ℝ)| ≤ N ^ testNu s lambda separation →
      k * (T : ℤ) + l * (P : ℤ) ≠ 0 →
      N ^ (-2 * degreeConstant s) ≤ |A * (R : ℝ) ^ s * ((k : ℝ) / P + (l : ℝ) / T)| ∧
        |A * (R : ℝ) ^ s * ((k : ℝ) / P + (l : ℝ) / T)| ≤
          N ^ (-((s : ℝ) * testRho s lambda / 2)) := by
  obtain ⟨hIlo, hIup, hIIlo, hIIup⟩ := coefficient_exponent_margins hs hlambda hlambda1 hsep
  have hlowerMargin : -2 * degreeConstant s <
      (s : ℝ) * testRho s lambda - testNu s lambda separation -
        2 * (degreeConstant s + testNu s lambda separation) := by linarith
  have hupperMargin : testNu s lambda separation + (s : ℝ) * testRho s lambda +
      testNu s lambda separation - 2 * (s : ℝ) * testRho s lambda <
        -((s : ℝ) * testRho s lambda / 2) := by linarith
  have hconst : 0 < A / (2 * p ^ s) := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Parameters.eventually_rpow_le_const_mul_rpow hconst hlowerMargin,
    Parameters.eventually_const_mul_rpow_le 2 hupperMargin]
      with N hN hlow hhigh
  intro P T R k l hP hT hAscale hRlow hRhigh hThigh hPlow hTlow hl hkB hlB hne
  have hAnu : A ≤ N ^ testNu s lambda separation := hAscale.trans
    (Real.rpow_le_rpow_of_exponent_le hN (testOmega_four_le_testNu hs hlambda hlambda1 hsep))
  obtain ⟨hlo, hup⟩ := scaled_mixed_rpow_bounds hP hT s hN hp hA
    (testNu_bounds hs hlambda hsep).1.le le_rfl hAnu hRlow hRhigh hThigh hPlow hTlow hl hkB hlB hne
  exact ⟨hlow.trans hlo, hup.trans hhigh⟩

end GelfondSarnak.TestGeometry
