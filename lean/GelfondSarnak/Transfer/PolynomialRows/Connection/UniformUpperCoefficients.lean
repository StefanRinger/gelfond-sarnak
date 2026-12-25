module

public import GelfondSarnak.Geometry.UpperTests

@[expose] public section

section UniformUpperCoefficientsScope

/-! # Uniform leading coefficients for the actual multibase upper tests

The strict margins are the recomputed multibase margins. The selected
positive lower bound precedes the threshold, and the varying leading
coefficient retains the exact `omega^4 / 100` reserve from the paper.
-/

set_option autoImplicit false

namespace GelfondSarnak.Transfer.PolynomialRows.Connection
noncomputable section
open Classical Filter Parameters TestGeometry

/-- Paper: b:glob-coefficient-uniformity, b:mb-moderatecoefficient.
The scaled Type-II coefficient has the original multibase moderate
range uniformly in every later leading coefficient in the allowed range. -/
theorem eventually_uniform_typeII_scaled_coefficients {s : ℕ} (hs : 2 ≤ s)
    {lambda separation p leadingLower : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation)
    (hp : 0 < p) (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      leading ≤ N ^ (testOmega s lambda separation ^ 4 / 100) →
      ∀ (P T R : ℕ) (k l : ℤ),
      0 < P → 0 < T →
      N ^ testRho s lambda / p ≤ (R : ℝ) → (R : ℝ) ≤ N ^ testRho s lambda →
      (T : ℝ) ≤ N ^ (degreeConstant s + testNu s lambda separation) →
      N ^ (2 * (s : ℝ) * testRho s lambda) ≤ P →
      N ^ (2 * (s : ℝ) * testRho s lambda) ≤ T →
      l ≠ 0 → |(k : ℝ)| ≤ N ^ testNu s lambda separation →
      |(l : ℝ)| ≤ N ^ testNu s lambda separation →
      k * (T : ℤ) + l * (P : ℤ) ≠ 0 →
      N ^ (-2 * degreeConstant s) ≤
        |leading * (R : ℝ) ^ s * ((k : ℝ) / P + (l : ℝ) / T)| ∧
      |leading * (R : ℝ) ^ s * ((k : ℝ) / P + (l : ℝ) / T)| ≤
        N ^ (-((s : ℝ) * testRho s lambda / 2)) := by
  obtain ⟨hIlo, hIup, hIIlo, hIIup⟩ := coefficient_exponent_margins hs hlambda hlambda1 hsep
  have hlowerMargin : -2 * degreeConstant s <
      (s : ℝ) * testRho s lambda - testNu s lambda separation -
        2 * (degreeConstant s + testNu s lambda separation) := by linarith
  have hupperMargin : testNu s lambda separation + (s : ℝ) * testRho s lambda +
      testNu s lambda separation - 2 * (s : ℝ) * testRho s lambda <
        -((s : ℝ) * testRho s lambda / 2) := by linarith
  have hconst : 0 < leadingLower / (2 * p ^ s) := by positivity
  have hbudget : testOmega s lambda separation ^ 4 / 100 ≤ testNu s lambda separation := by
    have hh := testOmega_four_le_testNu hs hlambda hlambda1 hsep
    have hnonneg : 0 ≤ testOmega s lambda separation ^ 4 := by positivity
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_rpow_le_const_mul_rpow hconst hlowerMargin,
    eventually_const_mul_rpow_le 2 hupperMargin] with N hN hlow hhigh
  intro leading hleadingLow hleadingHigh P T R k l hP hT hRlow hRhigh
    hThigh hPlow hTlow hl hkB hlB hne
  have hleadingNu : leading ≤ N ^ testNu s lambda separation :=
    hleadingHigh.trans (Real.rpow_le_rpow_of_exponent_le hN hbudget)
  obtain ⟨hlo, hup⟩ := scaled_mixed_rpow_bounds hP hT s hN hp hleadingLower
    (testNu_bounds hs hlambda hsep).1.le hleadingLow hleadingNu hRlow hRhigh
    hThigh hPlow hTlow hl hkB hlB hne
  exact ⟨hlow.trans hlo, hup.trans hhigh⟩

/-- Paper: b:glob-coefficient-uniformity, b:mb-moderatecoefficient.
The actual common-polynomial moduli give the original Type-II moderate
coefficient range, with a threshold before all varying leading
coefficients, rounded radix exponents, moduli and frequencies. -/
theorem eventually_uniform_typeII_upper_coefficients {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (star : ι)
    (hindep : ∀ i, i ≠ star → ¬ MultiplicativelyDependent (q i) (q star))
    {s p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hpdvd : p ∣ q star)
    {leadingLower : ℝ} (hleadingLower : 0 < leadingLower) :
    ∀ᶠ N : ℝ in atTop, ∀ leading : ℝ, leadingLower ≤ leading →
      leading ≤ N ^ (testOmega s (primeProportion (q star) p) (baseSeparation q star) ^ 4 / 100) →
      ∀ (k : ι → ℕ) (epsilon : ℝ),
      (∀ i, 0 < k i) → epsilon ≤ 1 / 1000 →
      epsilon ≤ testOmega s (primeProportion (q star) p) (baseSeparation q star) ^ 4 →
      (∀ i, ((q i ^ k i : ℕ) : ℝ) ≤ N ^ epsilon) →
      ∀ (i : ι) (h : ℕ) (u v : ℤ),
      ceilingHeight (q i ^ k i) N
        (bottomExponent star s (testRho s (primeProportion (q star) p))
          (testAlpha s (primeProportion (q star) p)) (degreeConstant s) i) ≤ h →
      v ≠ 0 → |(u : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star) →
      |(v : ℝ)| ≤ N ^ testNu s (primeProportion (q star) p) (baseSeparation q star) →
      let a := leading * ((p ^ primeScaleHeight p N (testRho s (primeProportion (q star) p)) : ℕ) : ℝ) ^ s *
        ((u : ℝ) / ((q i ^ k i) ^ h : ℕ) +
          (v : ℝ) / selectedTargetModulus (q star) (k star) N
            (testAlpha s (primeProportion (q star) p)) (degreeConstant s))
      N ^ (-2 * degreeConstant s) ≤ |a| ∧
        |a| ≤ N ^ (-((s : ℝ) * testRho s (primeProportion (q star) p) / 2)) := by
  have hlambda := primeProportion_pos (hq star) hp hpdvd
  have hlambda1 := (primeProportion_bounds (hq star) p).2
  have hsep := baseSeparation_pos q hq star hindep
  have hrho := testRho_pos hs hlambda
  have halpha := (testAlpha_bounds hs hlambda hlambda1).1
  have hC : (1 / 10 : ℝ) ≤ degreeConstant s :=
    (by norm_num : (1 / 10 : ℝ) ≤ 1).trans (degreeConstant_ge_one hs)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_uniform_typeII_scaled_coefficients hs hlambda hlambda1 hsep
      (show (0 : ℝ) < p by exact_mod_cast hp.pos) hleadingLower] with N hN hcoeff
  intro leading hleadingLow hleadingHigh k epsilon hk heps hepsomega hgrid i h u v hh hv hu hvbound
  dsimp only
  let T := selectedTargetModulus (q star) (k star) N
    (testAlpha s (primeProportion (q star) p)) (degreeConstant s)
  have hP : 0 < (q i ^ k i) ^ h := pow_pos (pow_pos (by have := hq i; omega) _) _
  have hT : 0 < T := selectedTargetModulus_pos (hq star) _ _ _ _
  obtain ⟨hminimum, hselected⟩ := minimum_modulus_exponent_budget hs hlambda hlambda1 hC heps
  have hTmin : N ^ (2 * (s : ℝ) * testRho s (primeProportion (q star) p)) ≤ (T : ℝ) :=
    selectedTargetModulus_minimum (hq star) (hk star) hN.le halpha.le (by linarith) (hgrid star) hminimum
  have hPmin : N ^ (2 * (s : ℝ) * testRho s (primeProportion (q star) p)) ≤ ((q i ^ k i) ^ h : ℕ) :=
    (bottomModuli_minimum q k hq hk star s hN.le hrho.le hselected i).trans
      (by exact_mod_cast bottomModuli_le_upper q k hq star s N _ _ (degreeConstant s) i hh)
  have hepsnu := hepsomega.trans (testOmega_four_le_testNu hs hlambda hlambda1 hsep)
  have hTupper : (T : ℝ) ≤
      N ^ (degreeConstant s + testNu s (primeProportion (q star) p) (baseSeparation q star)) :=
    (selectedTargetModulus_upper (hq star) (hk star) hN.le halpha.le (by linarith) (hgrid star)).trans
      (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith))
  have hR := primeScale_bounds hp.two_le hN.le hrho.le
  have hne := upper_numerator_ne_zero q k hq hk star hindep hs hp hpdvd hN hC heps
    hgrid i hh hv hu hvbound
  exact hcoeff leading hleadingLow hleadingHigh _ _ _ u v hP hT hR.1 hR.2
    hTupper hPmin hTmin hv hu hvbound hne

end
end GelfondSarnak.Transfer.PolynomialRows.Connection

end UniformUpperCoefficientsScope
